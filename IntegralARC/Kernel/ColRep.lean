module

public import IntegralARC.Kernel.MatrixMorita
public import IntegralARC.Kernel.ColumnGraph
public import IntegralARC.Kernel.LoopTransfer

/-! # List representations with a given system of cut idempotents -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  IntegralARC.Lift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

variable {k : Type} [CommRing k]

structure ColRep (B R : DifferentialGradedAlgebra.{0,0} k)
    (P : Type) [Fintype P] [DecidableEq P] where
  ε : P → R.A
  deg : ∀ p, ε p ∈ R.grading 0
  idem : ∀ p, ε p * ε p = ε p
  closed : ∀ p, R.d (ε p) = 0
  ρ : B.A →ₐ[k] Matrix P P R.A
  cut : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = ρ a * Matrix.diagonal ε
  cut' : ∀ a, Matrix.diagonal ε * ρ a * Matrix.diagonal ε = Matrix.diagonal ε * ρ a
  gr : ∀ m a, a ∈ B.grading m → ρ a ∈ mxGr R m
  d : CutD R (ε := ε) ρ

namespace ColRep

variable {A B R : DifferentialGradedAlgebra.{0,0} k} {P : Type} [Fintype P] [DecidableEq P]
  (F : ColRep B R P)

abbrev bim := colBim R F.deg F.idem F.closed F.ρ F.gr F.d F.cut
abbrev modR := colModule R F.deg F.idem F.closed
abbrev cv := colV R F.deg F.idem F.closed
abbrev rows (X : DifferentialGradedModule.{0,0,0} R) :=
  RowsOver.module X F.deg F.idem F.closed F.ρ F.cut' F.gr F.d
abbrev get (X : DifferentialGradedModule.{0,0,0} R) :=
  RowsOver.ent X F.deg F.idem F.closed F.ρ F.cut' F.gr F.d
abbrev rowsIso (X : DifferentialGradedModule.{0,0,0} R) :=
  RowsOver.homIso X F.deg F.idem F.closed F.ρ F.cut' F.gr F.d F.cut

def db : GradedDualBasis F.bim :=
  colDualBasis R F.deg F.idem F.closed F.ρ F.cut F.gr F.d

theorem projective : kProj R F.bim.rightModule :=
  colModule_leftOrthogonal R F.deg F.idem F.closed

def val : B.A →ₙₐ[k] Matrix P P R.A where
  toFun a := Matrix.diagonal F.ε * F.ρ a
  map_zero' := by simp
  map_add' a b := by rw [map_add, mul_add]
  map_smul' c x := by rw [map_smul, mul_smul_comm]; rfl
  map_mul' a b := by rw [map_mul, ← mul_assoc, ← mul_assoc, F.cut']

theorem val_apply (a : B.A) (p q : P) : F.val a p q = F.ε p * F.ρ a p q :=
  Matrix.diagonal_mul _ _ _ _

theorem val_left (a : B.A) (p q : P) : F.ε p * F.val a p q = F.val a p q := by
  rw [val_apply, ← mul_assoc, F.idem]

theorem val_right (a : B.A) (p q : P) : F.val a p q * F.ε q = F.val a p q := by
  exact (Matrix.mul_diagonal F.ε (F.val a) p q).symm.trans
    (congrFun (congrFun (F.cut' a) p) q)

theorem val_apply' (a : B.A) (p q : P) : F.val a p q = F.ρ a p q * F.ε q := by
  have h := (F.cut' a).symm.trans (F.cut a)
  exact (congrFun (congrFun h p) q).trans (Matrix.mul_diagonal _ _ _ _)

theorem val_one : F.val 1 = Matrix.diagonal F.ε := by
  change Matrix.diagonal F.ε * F.ρ 1 = _
  rw [map_one, mul_one]

theorem val_d (a : B.A) : F.val (B.d a) = mxD R (F.val a) :=
  (cutD_left R F.deg F.closed F.ρ F.cut' F.d a).trans
    (mxD_diagonal_mul R F.deg F.closed (F.ρ a)).symm

theorem val_mem {n : ℤ} {a : B.A} (h : a ∈ B.grading n) : F.val a ∈ mxGr R n := by
  intro p q
  rw [val_apply]
  simpa only [zero_add] using SetLike.mul_mem_graded (F.deg p) (F.gr n a h p q)

def Full : Prop := MatrixQI B R F.ε F.val

def Covers : Prop := ∃ (V : Type) (_ : Fintype V) (s : V → P), ∑ i, F.ε (s i) = 1

theorem counit (hs : F.Covers) (hq : F.Full) : IsIso (adjD F.bim).counit := by
  obtain ⟨V, t, s, h⟩ := hs
  exact Column.counit_of_matrixQI F.deg F.idem F.closed s F.ρ F.cut F.cut' F.gr F.d h hq

def restrict (φ : A.Hom B) : ColRep A R P where
  ε := F.ε
  deg := F.deg
  idem := F.idem
  closed := F.closed
  ρ := F.ρ.comp φ.toAlgebraHom
  cut _ := F.cut _
  cut' _ := F.cut' _
  gr m a ha := F.gr m _ (φ.map_grading m a ha)
  d a := by
    simp only [AlgHom.comp_apply]
    rw [φ.map_d]
    exact F.d _

theorem restrict_counit (φ : A.Hom B) (hφ : IsHomologicalEpi φ)
    (hs : F.Covers) (hq : F.Full) : IsIso (adjD (F.restrict φ).bim).counit := by
  have := F.counit hs hq
  refine Column.counit_of_restriction F.deg F.idem F.closed F.ρ F.cut F.gr F.d φ _
    (Iso.refl F.modR) ?_ hφ
  intro a y
  apply colV_ext R F.deg F.idem F.closed
  change F.cv (lact F.bim (φ.toAlgebraHom a) y) = F.cv (lact (F.restrict φ).bim a y)
  exact (colV_action F.deg F.idem F.closed F.ρ F.cut F.gr F.d _ _).trans
    (colV_action F.deg F.idem F.closed (F.restrict φ).ρ (F.restrict φ).cut
      (F.restrict φ).gr (F.restrict φ).d a y).symm

abbrev unit := Column.unit F.deg F.idem F.closed F.ρ F.cut F.cut' F.gr F.d

theorem full_iff : F.Full ↔ QuasiIso ((forgetToCochainComplex B).map F.unit) :=
  Column.matrixQI_iff F.deg F.idem F.closed F.ρ F.cut F.cut' F.gr F.d

end ColRep

end IntegralARC.Kernel
