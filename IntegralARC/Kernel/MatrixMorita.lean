module

public import IntegralARC.Kernel.MoritaUnit
public import IntegralARC.Kernel.ColumnRestrict

/-! # Generating list columns and localization -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.Column

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {k : Type} [CommRing k] {R : DifferentialGradedAlgebra.{0,0} k}
  {P : Type} [Fintype P] [DecidableEq P] {ε : P → R.A}
  (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p) (hεd : ∀ p, R.d (ε p) = 0)
  {V : Type} [Fintype V] (s : V → P)

local notation "N" => colModule R hε0 hεi hεd
local notation "cv" => colV R hε0 hεi hεd

def diagonalMap : regularModule R ⟶ N where
  toFun :=
    { toFun := fun x ↦ (⟨fun p ↦ ε p * x, fun p ↦ by rw [← mul_assoc, hεi]⟩ : colSub R ε)
      map_add' := fun x y ↦ colV_ext R hε0 hεi hεd (funext fun p ↦ mul_add (ε p) x y)
      map_smul' := fun c x ↦ colV_ext R hε0 hεi hεd (funext fun p ↦ mul_smul_comm c (ε p) x) }
  map_smul x a := colV_ext R hε0 hεi hεd (funext fun p ↦ (mul_assoc (ε p) x a).symm)
  map_grading n x hx p := by
    have h := SetLike.mul_mem_graded (hε0 p) (show x ∈ R.grading n from hx)
    rw [zero_add] at h
    exact h
  map_d := LinearMap.ext fun x ↦ by
    apply colV_ext
    funext p
    change ε p * R.d x = R.d (ε p * x)
    rw [DGA.leibniz_left R (hε0 p), hεd, zero_mul, zero_add]
    simp

def projection : N ⟶ regularModule R where
  toFun :=
    { toFun := fun y ↦ ∑ i, cv y (s i)
      map_add' := fun x y ↦ Finset.sum_add_distrib
      map_smul' := fun c x ↦ by
        change ∑ i, c • cv x (s i) = c • ∑ i, cv x (s i)
        rw [← Finset.smul_sum] }
  map_smul x a := (Finset.sum_mul _ _ a).symm
  map_grading _ _ hx := Submodule.sum_mem _ fun i _ ↦ hx (s i)
  map_d := LinearMap.ext fun x ↦ (map_sum R.d (fun i ↦ cv x (s i)) _).symm

theorem splitting (h : ∑ i, ε (s i) = 1) :
    diagonalMap hε0 hεi hεd ≫ projection hε0 hεi hεd s = 𝟙 _ := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro x
  change ∑ i, ε (s i) * x = x
  rw [← Finset.sum_mul, h, one_mul]

variable {B : DifferentialGradedAlgebra.{0,0} k} (ρ : B.A →ₐ[k] Matrix P P R.A)
  (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)
  (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)
  (hgr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr R m)
  (hd : CutD R (ε := ε) ρ)

local notation "T" => colBim R hε0 hεi hεd ρ hgr hd hcut

include hcut' in
theorem counit_of_matrixQI (hs : ∑ i, ε (s i) = 1)
    (hq : MatrixQI B R ε (fun a ↦ Matrix.diagonal ε * ρ a)) : IsIso (adjD (T)).counit := by
  refine counit_of_unit_regular (T) (colModule_isCompact R hε0 hεi hεd)
    _ _ (splitting hε0 hεi hεd s hs) ?_
  exact unit_regular_of_strict (T) (colModule_leftOrthogonal R hε0 hεi hεd)
    (RowsOver.homIso (N) hε0 hεi hεd ρ hcut' hgr hd hcut)
    ((matrixQI_iff hε0 hεi hεd ρ hcut hcut' hgr hd).mp hq)

theorem counit_of_restriction {A : DifferentialGradedAlgebra.{0,0} k} (φ : A.Hom B)
    (M : Bimodule A R) (e : (T).rightModule ≅ M.rightModule)
    (he : ∀ a y, e.hom.toFun (lact (T) (φ.toAlgebraHom a) y) = lact M a (e.hom.toFun y))
    (hφ : IsHomologicalEpi φ) [IsIso (adjD (T)).counit] : IsIso (adjD M).counit := by
  obtain ⟨_, _⟩ := (isHomologicalEpi_iff_fullyFaithful φ).mp hφ
  let L := ((adjD (T)).fullyFaithfulROfIsIsoCounit.comp
    (Functor.FullyFaithful.ofFullyFaithful (derivedRestriction φ)))
  let J := L.ofIso (colHomRestrictIso φ M (T) e he).symm
  have := J.full
  have := J.faithful
  exact (adjD M).counit_isIso_of_R_fully_faithful

end IntegralARC.Kernel.Column
