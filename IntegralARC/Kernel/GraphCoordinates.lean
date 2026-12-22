module

public import IntegralARC.Kernel.ColRep

/-! # The entries of a rectangular graph bimodule -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.ColRep

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  IntegralARC.Lift MulOpposite

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [CommRing k] {A B R : DifferentialGradedAlgebra.{0,0} k}
  {P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (I : ColRep A R P) (F : ColRep B R Q)

abbrev graph := compTensor I.bim (homDualBimodule F.bim)

def graphRows : (graph I F).rightModule ≅ F.rows I.modR :=
  F.db.evalIso I.modR ≪≫ (F.rowsIso I.modR).symm

def mat : (graph I F).rightModule.M →ₗ[k] Matrix P Q R.A where
  toFun x := Matrix.of fun p q ↦ I.cv (F.get I.modR ((graphRows I F).hom.toFun x) q) p
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

local notation "G" => graph I F
local notation "M" => mat I F
local notation "grIso" => graphRows I F
local notation "V" => F.get I.modR
local notation "pureM" => (tensorPure (homDualBimodule F.bim) I.modR).toLinearMap

theorem mat_cut (z : (G).rightModule.M) :
    (∀ p q, I.ε p * M z p q = M z p q) ∧ (∀ p q, M z p q * F.ε q = M z p q) := by
  refine ⟨fun p q ↦ colV_mem R I.deg I.idem I.closed (V ((grIso).hom.toFun z) q) p, fun p q ↦ ?_⟩
  exact congrArg (fun t ↦ I.cv t p) (RowsOver.ent_mem I.modR F.deg F.idem F.closed F.ρ F.cut'
    F.gr F.d ((grIso).hom.toFun z) q)

theorem mat_mem {n : ℤ} {z : (G).rightModule.M} :
    z ∈ (G).rightModule.grading n ↔ ∀ p q, M z p q ∈ R.grading n := by
  constructor
  · intro h p q
    exact (grIso).hom.map_grading n _ h q p
  · intro h
    have he : (grIso).inv.toFun ((grIso).hom.toFun z) = z :=
      LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (grIso).hom_inv_id) z
    exact he ▸ (grIso).inv.map_grading n _ (fun q p ↦ h p q)

theorem mat_inj : Function.Injective M := by
  intro z w h
  have e : (grIso).hom.toFun z = (grIso).hom.toFun w := by
    apply RowsOver.ent_ext
    funext q
    apply colV_ext
    funext p
    exact congrFun (congrFun h p) q
  have d := congrArg (grIso).inv.toFun e
  have a (t : (G).rightModule.M) : (grIso).inv.toFun ((grIso).hom.toFun t) = t :=
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (grIso).hom_inv_id) t
  exact (a z).symm.trans (d.trans (a w))

theorem mat_exists (y : Matrix P Q R.A)
    (hl : ∀ p q, I.ε p * y p q = y p q) (hr : ∀ p q, y p q * F.ε q = y p q) : ∃ z, M z = y := by
  let c (q : Q) : I.modR.M := (⟨fun p ↦ y p q, fun p ↦ hl p q⟩ : colSub R I.ε)
  have he (q : Q) : op (F.ε q) • c q = c q := by
    apply colV_ext
    funext p
    exact hr p q
  let w := RowsOver.mk I.modR F.deg F.idem F.closed F.ρ F.cut' F.gr F.d c he
  have d : (grIso).hom.toFun ((grIso).inv.toFun w) = w :=
    LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (grIso).inv_hom_id) w
  refine ⟨(grIso).inv.toFun w, ?_⟩
  change Matrix.of (fun p q ↦ I.cv (V ((grIso).hom.toFun ((grIso).inv.toFun w)) q) p) = y
  rw [d]; rfl

theorem mat_d (z : (G).rightModule.M) (p : P) (q : Q) :
    M ((G).rightModule.d z) p q = R.d (M z p q) := by
  have e : (grIso).hom.toFun ((G).rightModule.d z) =
      (F.rows I.modR).d ((grIso).hom.toFun z) := LinearMap.congr_fun (grIso).hom.map_d z
  exact congrArg (fun x ↦ I.cv (V x q) p) e

theorem mat_smul (z : (G).rightModule.M) (b : B.A) :
    M (op b • z) = M z * F.val b := by
  ext p q
  change I.cv (V ((grIso).hom.toFun (op b • z)) q) p = _
  rw [(grIso).hom.map_smul]
  change colV R I.deg I.idem I.closed
    (∑ r, op (F.ρ b r q) • V ((grIso).hom.toFun z) r) p = _
  rw [colV_sum, Finset.sum_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  change M z p r * F.ρ b r q = M z p r * F.val b r q
  rw [val_apply, ← mul_assoc, (mat_cut I F z).2]

variable (X : DifferentialGradedModule.{0,0,0} R)

theorem rows_inv {n : ℤ} (g : HomogeneousMap R F.modR X n) :
    (F.rowsIso X).inv.toFun (((homPresentation F.bim X).homogeneousEquiv n).symm g).1 =
    (RowsOver.homRow X F.deg F.idem F.closed F.ρ F.cut' F.gr F.d n g).val := by
  let z := RowsOver.homRow X F.deg F.idem F.closed F.ρ F.cut' F.gr F.d n g
  have h := HomModuleData.compare_homogeneousEquiv
    (RowsOver.homData X F.deg F.idem F.closed F.ρ F.cut' F.gr F.d F.cut)
    (homPresentation F.bim X) n z
  have h' : (F.rowsIso X).hom.gradedMap n z =
      ((homPresentation F.bim X).homogeneousEquiv n).symm g := by
    apply ((homPresentation F.bim X).homogeneousEquiv n).injective
    rw [LinearEquiv.apply_symm_apply]
    exact h.trans (RowsOver.rowHom_homRow _ _ _ _ _ _ _ _ _ g)
  have e := congrArg (fun u ↦ (F.rowsIso X).inv.toFun u.val) h'.symm
  exact e.trans (LinearMap.congr_fun
    (congrArg DifferentialGradedModule.Hom.toFun (F.rowsIso X).hom_inv_id) z.val)

theorem mat_pure {m n : ℤ} (x : I.modR.grading m) (f : (homDualModule F.bim).grading n)
    (p : P) (q : Q) :
    M (pureM x.val f.val) p q = I.cv x p *
      ((homDualPresentation F.bim).homogeneousEquiv n f).val (colGen R F.deg F.idem F.closed q) := by
  change I.cv (V ((F.rowsIso I.modR).inv.toFun
    ((F.db.evalIso I.modR).hom.toFun (pureM x.val f.val))) q) p = _
  rw [GradedDualBasis.evalIso_hom]
  change I.cv (V ((F.rowsIso I.modR).inv.toFun
    ((DifferentialGraded.Bimodule.evalHom F.bim I.modR).toFun (pureM x.val f.val))) q) p = _
  erw [evalHom_pure F.bim I.modR x.val f.val, evalTotal_apply F.bim I.modR m n x f,
    rows_inv F I.modR]
  rfl

end IntegralARC.Kernel.ColRep
