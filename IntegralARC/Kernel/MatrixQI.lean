module

public import IntegralARC.Kernel.ColumnUnit

/-! # Matrix form of the regular unit criterion

A column sends a path to a matrix cut at both ends. This file identifies
the cone lifting property for such matrices with the ordinary derived unit
test. All the equations are on the total modules.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule MulOpposite

variable {k : Type} [CommRing k] {B R : DifferentialGradedAlgebra.{0,0} k}
  {P : Type} [Fintype P] [DecidableEq P]

def Cut (ε : P → R.A) (x : Matrix P P R.A) : Prop :=
  (∀ p q, ε p * x p q = x p q) ∧ (∀ p q, x p q * ε q = x p q)

/-- Exactness of the cone on the cut representation. -/
def MatrixQI (B R : DifferentialGradedAlgebra.{0,0} k)
    (ε : P → R.A) (f : B.A → Matrix P P R.A) : Prop :=
  ∀ m : ℤ, ∀ v ∈ B.grading (m + 1), ∀ y ∈ mxGr R m, Cut (R := R) ε y →
    B.d v = 0 → f v = mxD R y →
    ∃ a ∈ B.grading m, ∃ b ∈ mxGr R (m - 1), Cut (R := R) ε b ∧
      B.d a = v ∧ f a = y + mxD R b

theorem cone_lift {V Y : DifferentialGradedModule.{0,0,0} B} (f : V ⟶ Y) :
    QuasiIso ((forgetToCochainComplex B).map f) ↔
    ∀ m : ℤ, ∀ v ∈ V.grading (m+1), ∀ y ∈ Y.grading m, V.d v = 0 → f.toFun v = Y.d y →
      ∃ a ∈ V.grading m, ∃ b ∈ Y.grading (m-1), V.d a = v ∧ f.toFun a = y + Y.d b := by
  constructor
  · intro h m v hv y hy hd he
    have hf := isQuasiIsomorphism_of_quasiIso _ h
    obtain ⟨w, hw, hdw⟩ := (hf (m+1)).2 v hv hd ⟨y, by simpa using hy, he.symm⟩
    rw [add_sub_cancel_right] at hw
    have hc : Y.d (y - f.toFun w) = 0 := by
      have e : f.toFun (V.d w) = Y.d (f.toFun w) := congrArg (fun g ↦ g w) f.map_d
      rw [map_sub, ← e, hdw, he, sub_self]
    obtain ⟨x, hx, hdx, z, hz, hdz⟩ :=
      (hf m).1 _ (sub_mem hy (f.map_grading m w hw)) hc
    refine ⟨w + x, add_mem hw hx, -z, neg_mem hz, by rw [map_add, hdw, hdx, add_zero], ?_⟩
    rw [map_add, map_neg, hdz]; abel
  · intro h
    apply quasiIso_of_isQuasiIsomorphism
    intro m
    constructor
    · intro y hy hdy
      obtain ⟨a, ha, b, hb, hda, he⟩ :=
        h m 0 (zero_mem _) y hy (map_zero _) ((map_zero _).trans hdy.symm)
      exact ⟨a, ha, hda, -b, neg_mem hb, by rw [map_neg, he]; abel⟩
    · rintro v hv hd ⟨y, hy, hdy⟩
      obtain ⟨a, ha, _, _, hda, _⟩ := h (m-1) v (by simpa using hv) y hy hd hdy.symm
      exact ⟨a, ha, hda⟩

namespace Column

variable {ε : P → R.A}
  (hε0 : ∀ p, ε p ∈ R.grading 0) (hεi : ∀ p, ε p * ε p = ε p) (hεd : ∀ p, R.d (ε p) = 0)
  (ρ : B.A →ₐ[k] Matrix P P R.A)
  (hcut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε)
  (hcut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a)
  (hgr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr R m)
  (hd : CutD R (ε := ε) ρ)

local notation "N" => colModule R hε0 hεi hεd
local notation "Rows" => RowsOver.module (N) hε0 hεi hεd ρ hcut' hgr hd
local notation "get" => RowsOver.ent (N) hε0 hεi hεd ρ hcut' hgr hd
local notation "cv" => colV R hε0 hεi hεd
local notation "U" => unit hε0 hεi hεd ρ hcut hcut' hgr hd

def mat : (Rows).M →ₗ[k] Matrix P P R.A where
  toFun x := Matrix.of fun p q ↦ cv (get x q) p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local notation "M" => mat hε0 hεi hεd ρ hcut' hgr hd

theorem mat_cut (y : (Rows).M) : Cut (R := R) ε (M y) := by
  refine ⟨fun p q ↦ colV_mem R hε0 hεi hεd (get y q) p, fun p q ↦ ?_⟩
  exact congrArg (fun t ↦ cv t p) (RowsOver.ent_mem (N) hε0 hεi hεd ρ hcut' hgr hd y q)

theorem mat_mem {y : (Rows).M} {m : ℤ} : M y ∈ mxGr R m ↔ y ∈ (Rows).grading m :=
  ⟨fun h q p ↦ h p q, fun h p q ↦ h q p⟩

theorem mat_inj : Function.Injective M := by
  intro x y e
  apply RowsOver.ent_ext
  funext q
  apply colV_ext
  funext p
  exact congrFun (congrFun e p) q

theorem mat_exists {y : Matrix P P R.A} (hy : Cut (R := R) ε y) : ∃ z, M z = y := by
  let c (q : P) : (N).M := (⟨fun p ↦ y p q, fun p ↦ hy.1 p q⟩ : colSub R ε)
  have he (q : P) : op (ε q) • c q = c q := by
    apply colV_ext
    funext p
    exact hy.2 p q
  exact ⟨RowsOver.mk (N) hε0 hεi hεd ρ hcut' hgr hd c he, rfl⟩

theorem mat_d (y : (Rows).M) : M ((Rows).d y) = mxD R (M y) := rfl

theorem mat_U (x : B.A) : M ((U).toFun x) = Matrix.diagonal ε * ρ x := by
  ext p q
  rw [Matrix.diagonal_mul]
  exact unit_entry hε0 hεi hεd ρ hcut hcut' hgr hd x p q

theorem matrixQI_iff :
    MatrixQI B R ε (fun a ↦ Matrix.diagonal ε * ρ a) ↔
      QuasiIso ((forgetToCochainComplex B).map (U)) := by
  rw [cone_lift]
  constructor
  · intro h m v hv y hy hdv he
    obtain ⟨a, ha, b, hb, hc, hda, hfa⟩ :=
      h m v hv (M y) ((mat_mem _ _ _ _ _ _ _).mpr hy) (mat_cut _ _ _ _ _ _ _ y) hdv
        ((mat_U _ _ _ _ _ _ _ _ v).symm.trans (congrArg M he))
    obtain ⟨z, rfl⟩ := mat_exists hε0 hεi hεd ρ hcut' hgr hd hc
    refine ⟨a, ha, z, (mat_mem _ _ _ _ _ _ _).mp hb, hda, mat_inj _ _ _ _ _ _ _ ?_⟩
    rw [map_add, mat_d]
    exact (mat_U _ _ _ _ _ _ _ _ a).trans hfa
  · intro h m v hv y hy cy hdv he
    obtain ⟨z, rfl⟩ := mat_exists hε0 hεi hεd ρ hcut' hgr hd cy
    have e : (U).toFun v = (Rows).d z := mat_inj _ _ _ _ _ _ _
      ((mat_U _ _ _ _ _ _ _ _ v).trans he)
    obtain ⟨a, ha, b, hb, hda, hfa⟩ := h m v hv z ((mat_mem _ _ _ _ _ _ _).mp hy) hdv e
    refine ⟨a, ha, M b, (mat_mem _ _ _ _ _ _ _).mpr hb, mat_cut _ _ _ _ _ _ _ _, hda, ?_⟩
    exact (mat_U _ _ _ _ _ _ _ _ a).symm.trans ((congrArg M hfa).trans (map_add M _ _))

end Column

end IntegralARC.Kernel
