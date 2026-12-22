module

public import IntegralARC.Kernel.GraphCharts
public import IntegralARC.Kernel.LocalizeUnit

/-! # From a full matrix comparison to a localized unit on a row chart -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  DifferentialGradedAlgebra WindowLift MulOpposite

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {k : Type} [CommRing k] {A B R : DifferentialGradedAlgebra.{0,0} k}
  {P : Type} [Fintype P] [DecidableEq P]

structure PathMatrix (B R : DifferentialGradedAlgebra.{0,0} k) (ε : P → R.A) where
  f : B.A →ₗ[k] Matrix P P R.A
  mul : ∀ x y, f (x*y) = f x * f y
  cut : ∀ a, Cut (R := R) ε (f a)
  grade : ∀ n a, a ∈ B.grading n → f a ∈ mxGr R n
  diff : ∀ a, f (B.d a) = mxD R (f a)

def ColRep.pathMatrix (F : ColRep B R P) : PathMatrix B R F.ε where
  f := F.val.toLinearMap
  mul := map_mul F.val
  cut a := ⟨F.val_left a, F.val_right a⟩
  grade _ _ h := F.val_mem h
  diff := F.val_d

namespace PathMatrix
omit [DecidableEq P]

variable {ε : P → R.A} (D : PathMatrix B R ε)

theorem rev_prod (a b : (oppAlgebra B).A) :
    reverseMap B R D.f (a*b) = reverseMap B R D.f a * reverseMap B R D.f b := by
  induction a using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
  | zero => simp [reverseMap]
  | add a c ha hc =>
    simp only [reverseMap, add_mul, map_add] at *
    rw [ha, hc]
  | @homogeneous n a =>
    induction b using DirectSum.Decomposition.inductionOn (oppAlgebra B).grading with
    | zero => simp [reverseMap]
    | add b c hb hc =>
      simp only [reverseMap, mul_add, map_add] at *
      rw [hb, hc]
    | @homogeneous m b =>
      simp only [reverseMap, rev, LinearEquiv.symm_symm]
      rw [(opposite k B).map_mul_of_mem n m _ _ a.property b.property,
        DifferentialGraded.map_units_smul, D.mul, Units.smul_def, map_zsmul, ← Units.smul_def]
      ext i j
      rw [Matrix.smul_apply, tr_apply, Matrix.mul_apply, map_sum, Finset.smul_sum, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [tr_apply, tr_apply, rev_mul R
        (D.grade m _ (((opposite k B).mem_grading_iff _ _).mp b.property) j t)
        (D.grade n _ (((opposite k B).mem_grading_iff _ _).mp a.property) t i), mul_comm n m]

def oppositeMatrix (he : ∀ p, ε p ∈ R.grading 0) :
    PathMatrix (oppAlgebra B) (oppAlgebra R) (rev R ∘ ε) where
  f := (tr R).toLinearMap ∘ₗ D.f ∘ₗ (rev B).symm.toLinearMap
  mul := D.rev_prod
  cut a := (tr_cut R he _).mpr (D.cut _)
  grade n a h := (tr_mem R n _).mpr (D.grade _ _ (((opposite k B).mem_grading_iff _ _).mp h))
  diff a := by
    change tr R (D.f ((opposite k B).equiv ((oppAlgebra B).d a))) = mxD _ (tr R _)
    rw [(opposite k B).map_d, D.diff, tr_d]
    rfl

variable (φ : A.Hom B) {X : DifferentialGradedModule.{0,0,0} A}

abbrev spec := matrixSpec A R ε (D.f ∘ φ.toAlgebraHom)

variable (C : Chart (D.spec φ) X ε)

def compare : restrictScalars φ (regularModule B) ⟶ X :=
  C.hom
    { toFun := fun x ↦ D.f x
      map_add' x y := by rw [map_add]; rfl
      map_smul' c x := by rw [map_smul]; rfl }
    (fun a p q ↦ ⟨(D.cut a).1 p q, (D.cut a).2 p q⟩)
    (fun n a h ↦ D.grade n _ h)
    (fun x p ↦ congrFun (D.diff x) p)
    (fun x a p ↦ congrFun (D.mul x (φ.toAlgebraHom a)) p)

theorem compare_apply (x : B.A) : C.m ((D.compare φ C).toFun x) = D.f x :=
  by unfold compare; erw [Chart.m_hom]; rfl

theorem compare_quasiIso (h : MatrixQI B R ε D.f) :
    QuasiIso ((forgetToCochainComplex A).map (D.compare φ C)) := by
  apply (cone_lift _).mpr
  intro n v hv y hy hd hf
  have hs : Cut (R := R) ε (Matrix.of (C.m y)) :=
    ⟨fun p q ↦ (C.supp y p q).1, fun p q ↦ (C.supp y p q).2⟩
  have hm : D.f v = mxD R (Matrix.of (C.m y)) := by
    ext p q
    rw [← D.compare_apply φ C, hf, C.diff]
    rfl
  obtain ⟨a, ha, b, hb, hc, hda, hfa⟩ := h n v hv _ ((C.deg n y).mp hy) hs hd hm
  obtain ⟨z, hz⟩ := C.onto b (fun p q ↦ ⟨hc.1 p q, hc.2 p q⟩)
  refine ⟨a, ha, z, (C.deg _ _).mpr (by rw [hz]; exact hb), hda, C.inj ?_⟩
  rw [compare_apply, hfa, map_add]
  funext p q
  rw [Pi.add_apply, C.diff, hz]
  rfl

def unit : regularModule A ⟶ X := regMap φ ≫ D.compare φ C

theorem unit_apply (a : A.A) : C.m ((D.unit φ C).toFun a) = D.f (φ.toAlgebraHom a) := by
  change C.m ((D.compare φ C).toFun ((regMap φ).toFun a)) = _
  rw [regMap_apply, compare_apply]

theorem local_unit {ι : Type} (K : ι → derivedCategory' A) [∀ i, IsCompactObject.{0} (K i)]
    (hl : PathLocal K φ) (h : MatrixQI B R ε D.f) :
    IsIso ((localize K).map ((toDerivedCategory' A).map (D.unit φ C))) := by
  have : IsIso ((toDerivedCategory' A).map (D.compare φ C)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr (D.compare_quasiIso φ C h)
  unfold PathLocal at hl
  rw [unit, Functor.map_comp, Functor.map_comp]
  infer_instance

end PathMatrix
end IntegralARC.Kernel
