/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.ScalarExtension

/-! # Specialization of the crossing algebra

The integral projective line, punctured square and crossing specialize
to their counterparts over the chosen commutative ring.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Kernel hiding GradedComplex
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.Env IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open IntegralARC.BaseChange
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

attribute [local instance 10000] altAlgModHigh altModModHigh

/-- `p1Data ℤ withPin` specializes to `p1Data R withPin` for every commutative ring `R`. -/
lemma p1Data_specializesTo (R : Type) [CommRing R] (withPin : Bool) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    SpecializesTo (p1Data ℤ withPin).toQuiverDGData (p1Data R withPin).toQuiverDGData := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  refine ⟨fun _ ↦ rfl, fun {i j} a ↦ ?_⟩
  change qSpecializePaths R (p1LabelBoundary (withPin := withPin) ℤ a.1) =
    p1LabelBoundary (withPin := withPin) R a.1
  have hpA : ∀ (l : P1Label) (hl : l.isPin = false),
      qSpecializePaths R (pA (withPin := withPin) ℤ l hl) = pA (withPin := withPin) R l hl :=
    fun l hl ↦ qSpecializePaths_ofArrow R (mkA (withPin := withPin) l hl)
  have hpa0 : qSpecializePaths R (pa0 (withPin := withPin) ℤ) = pa0 (withPin := withPin) R := by
    simp [pa0, hpA]
  have hpa1 : qSpecializePaths R (pa1 (withPin := withPin) ℤ) = pa1 (withPin := withPin) R := by
    simp [pa1, hpA]
  have hpb0 : qSpecializePaths R (pb0 (withPin := withPin) ℤ) = pb0 (withPin := withPin) R := by
    simp [pb0, hpA]
  have hpb1 : qSpecializePaths R (pb1 (withPin := withPin) ℤ) = pb1 (withPin := withPin) R := by
    simp [pb1, hpA]
  have hspa0 : qSpecializePaths R (spa0 (withPin := withPin) ℤ) = spa0 (withPin := withPin) R := by
    simp [spa0, hpA]
  have hspa1 : qSpecializePaths R (spa1 (withPin := withPin) ℤ) = spa1 (withPin := withPin) R := by
    simp [spa1, hpA]
  have hspa2 : qSpecializePaths R (spa2 (withPin := withPin) ℤ) = spa2 (withPin := withPin) R := by
    simp [spa2, hpA]
  have hspb0 : qSpecializePaths R (spb0 (withPin := withPin) ℤ) = spb0 (withPin := withPin) R := by
    simp [spb0, hpA]
  have hspb1 : qSpecializePaths R (spb1 (withPin := withPin) ℤ) = spb1 (withPin := withPin) R := by
    simp [spb1, hpA]
  have hspb2 : qSpecializePaths R (spb2 (withPin := withPin) ℤ) = spb2 (withPin := withPin) R := by
    simp [spb2, hpA]
  cases a.1 with
  | eta => simp [p1LabelBoundary, hpA]
  | abvR w k | rel1 k | rel3 k | rel4 k | rel6 k =>
    fin_cases k <;> simp [p1LabelBoundary, lhs4, hpa0, hpa1, hpb0, hpb1, hpA]
  | cR k | rel6S k =>
    fin_cases k <;> simp [p1LabelBoundary, hspa0, hspa1, hspa2, hpA]
  | qR w k | vzR w k | rel4S k | rel4U k =>
    fin_cases k <;> simp [p1LabelBoundary, corrS4, corrU4, hpa0, hpa1, hpb0, hpb1,
      hspa0, hspa1, hspa2, hspb0, hspb1, hspb2, hpA]
  | rel1S k | rel5 k =>
    fin_cases k <;> simp [p1LabelBoundary, hpa0, hpa1, hpA]
  | rel3S k =>
    fin_cases k <;> simp [p1LabelBoundary, hpA]
  | rel5S k =>
    fin_cases k <;> simp [p1LabelBoundary, hspa0, hspa1, hspa2, hpA]
  | mnR w isX | rel7S isX =>
    cases isX <;> simp [p1LabelBoundary, dot3, tele3, hpb0, hpb1, hspb0, hspb1, hspb2, hpA]
  | _ =>
    simp [p1LabelBoundary, dot3, dot4, tele3, tele4, corrW4, hpb0, hpb1,
      hspa0, hspa1, hspa2, hspb0, hspb1, hspb2, hpA]

/-- Strict base-change isomorphism `baseChangeDGA R (p1PinFD ℤ) ≃ p1PinFD R`. -/
def bcP1PinIso (R : Type) [CommRing R] :
    StrictDGAIso (baseChangeDGA R (p1PinFD ℤ).toDGA) (p1PinFD R).toDGA :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
  { fwd := (p1Data_specializesTo R true).scalarHom
    inv := (p1Data_specializesTo R true).scalarInv
    left_inv := (qPathScalarEquiv R).symm_apply_apply
    right_inv := (qPathScalarEquiv R).apply_symm_apply }

lemma bcP1PinIso_spec_ofPath (R : Type) [CommRing R] (p : TauCeti.Quiver.TotalPath (P1V true)) :
    bcSpec (bcP1PinIso R) (ofPath (k := ℤ) p : pathAlgebra ℤ (P1V true)) =
      (ofPath (k := R) p : pathAlgebra R (P1V true)) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver true
  exact qSpecializePaths_ofPath R p

lemma bcP1PinIso_spec_pinProj (R : Type) [CommRing R] (b : Bool) (x : (p1PinFD ℤ).toDGA.A) :
    bcSpec (bcP1PinIso R) (pinProj ℤ b x) = pinProj R b (bcSpec (bcP1PinIso R) x) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver true
  induction x using TauCeti.PathAlgebra.induction_linear with
  | zero => simp [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single p z =>
    rw [single_eq_smul_ofPath, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    have hpp : ∀ (S : Type) [CommRing S] (q : TauCeti.Quiver.TotalPath (P1V true)),
        pathPinProj S b (ofPath (k := S) q) =
          if pathHasPin q.2.2 = b then ofPath (k := S) q else 0 := fun S _ q ↦ by
      have h := (pathAlgebraBasis S (P1V true)).constr_basis S
        (fun t : TauCeti.Quiver.TotalPath (P1V true) ↦
          if pathHasPin t.2.2 = b then pathAlgebraBasis S (P1V true) t else 0) q
      simpa [pathPinProj, coe_pathAlgebraBasis] using h
    change bcSpec (bcP1PinIso R) (pathPinProj ℤ b (ofPath p)) =
      pathPinProj R b (bcSpec (bcP1PinIso R) (ofPath p))
    rw [hpp, bcP1PinIso_spec_ofPath, hpp]
    split_ifs
    · exact bcP1PinIso_spec_ofPath R p
    · exact map_zero _

/-- Strict base-change isomorphism `baseChangeDGA R (p1AA ℤ) ≃ p1AA R`. -/
def bcP1AAIso (R : Type) [CommRing R] :
    StrictDGAIso (baseChangeDGA R (p1AA ℤ)) (p1AA R) :=
  bcTensorDGA (bcP1PinIso R) (bcP1PinIso R)

lemma bcP1AAIso_spec_aaProj (R : Type) [CommRing R] (a b : Bool) (z : (p1AA ℤ).A) :
    bcSpec (bcP1AAIso R) (aaProj ℤ a b z) = aaProj R a b (bcSpec (bcP1AAIso R) z) := by
  refine dgaTensor_induction (p1PinFD ℤ).toDGA (p1PinFD ℤ).toDGA
    (P := fun w ↦ bcSpec (bcP1AAIso R) (aaProj ℤ a b w) = aaProj R a b (bcSpec (bcP1AAIso R) w))
    (by simp [map_zero]) (fun u v hu hv ↦ by simp only [map_add, hu, hv]) (fun _ _ x y ↦ ?_) z
  change bcSpec (bcP1AAIso R) (aaProj ℤ a b (x.1 ᵍ⊗ₜ[ℤ] y.1 :
      (p1PinFD ℤ).toDGA.grading ᵍ⊗[ℤ] (p1PinFD ℤ).toDGA.grading)) = _
  rw [aaProj_tmul]
  change bcSpec (bcP1AAIso R) (GradedTensorProduct.of ℤ _ _ (pinProj ℤ a x.1 ⊗ₜ[ℤ] pinProj ℤ b y.1)) =
    aaProj R a b (bcSpec (bcP1AAIso R) (GradedTensorProduct.of ℤ _ _ (x.1 ⊗ₜ[ℤ] y.1)))
  dsimp only [bcP1AAIso]
  rw [bcTensorDGA_spec_tmul, bcTensorDGA_spec_tmul, bcP1PinIso_spec_pinProj,
    bcP1PinIso_spec_pinProj]
  exact (aaProj_tmul R a b _ _).symm

lemma bcP1AAIso_spec_aaSub (R : Type) [CommRing R] {a b : Bool} {z : (p1AA ℤ).A}
    (hz : z ∈ aaSub ℤ a b) : bcSpec (bcP1AAIso R) z ∈ aaSub R a b := by
  rw [mem_aaSub_iff, ← bcP1AAIso_spec_aaProj, aaProj_eq_self_of_mem ℤ hz]

/-- Componentwise specialization ring hom `PSAlg ℤ →+* PSAlg R`. -/
def bcPSSpecRing (R : Type) [CommRing R] : PSAlg ℤ →+* PSAlg R where
  toFun x :=
    { d0 := ⟨bcSpec (bcP1AAIso R) x.d0.1, bcP1AAIso_spec_aaSub R x.d0.2⟩
      j1 := ⟨bcSpec (bcP1AAIso R) x.j1.1, bcP1AAIso_spec_aaSub R x.j1.2⟩
      j2 := ⟨bcSpec (bcP1AAIso R) x.j2.1, bcP1AAIso_spec_aaSub R x.j2.2⟩
      u12 := ⟨bcSpec (bcP1AAIso R) x.u12.1, bcP1AAIso_spec_aaSub R x.u12.2⟩
      u21 := ⟨bcSpec (bcP1AAIso R) x.u21.1, bcP1AAIso_spec_aaSub R x.u21.2⟩ }
  map_zero' := PSAlg.ext_val (map_zero _) (map_zero _) (map_zero _) (map_zero _) (map_zero _)
  map_one' := PSAlg.ext_val (map_one _) (map_zero _) (map_zero _) (map_zero _) (map_zero _)
  map_add' x y := PSAlg.ext_val (map_add _ _ _) (map_add _ _ _) (map_add _ _ _)
    (map_add _ _ _) (map_add _ _ _)
  map_mul' x y := PSAlg.ext_val
    (by simp [map_mul])
    (by simp [map_add, map_mul])
    (by simp [map_add, map_mul])
    (by simp [map_add, map_mul])
    (by simp [map_add, map_mul])

def bcPSFwd (R : Type) [CommRing R] :
    (baseChangeDGA R (puncturedSquareFD ℤ).toDGA).Hom (puncturedSquareFD R).toDGA :=
  bcHomOfRingHom (bcPSSpecRing R)
    (fun n x hx ↦ ⟨bcSpec_mem (bcP1AAIso R) hx.1, bcSpec_mem (bcP1AAIso R) hx.2.1,
      bcSpec_mem (bcP1AAIso R) hx.2.2.1, bcSpec_mem (bcP1AAIso R) hx.2.2.2.1,
      bcSpec_mem (bcP1AAIso R) hx.2.2.2.2⟩)
    (fun x ↦ PSAlg.ext_val
      (by
        change bcSpec (bcP1AAIso R) (aaProj ℤ false false ((p1AA ℤ).d x.d0.1 + (p1AA ℤ).d x.j1.1 + (p1AA ℤ).d x.j2.1)) =
          aaProj R false false ((p1AA R).d (bcSpec (bcP1AAIso R) x.d0.1) + (p1AA R).d (bcSpec (bcP1AAIso R) x.j1.1) + (p1AA R).d (bcSpec (bcP1AAIso R) x.j2.1))
        simp only [bcP1AAIso_spec_aaProj, map_add, bcSpec_d (bcP1AAIso R)])
      (by
        change bcSpec (bcP1AAIso R) (aaProj ℤ true false ((p1AA ℤ).d x.j1.1 + (p1AA ℤ).d x.u12.1 + (p1AA ℤ).d x.u21.1)) =
          aaProj R true false ((p1AA R).d (bcSpec (bcP1AAIso R) x.j1.1) + (p1AA R).d (bcSpec (bcP1AAIso R) x.u12.1) + (p1AA R).d (bcSpec (bcP1AAIso R) x.u21.1))
        simp only [bcP1AAIso_spec_aaProj, map_add, bcSpec_d (bcP1AAIso R)])
      (by
        change bcSpec (bcP1AAIso R) (aaProj ℤ false true ((p1AA ℤ).d x.j2.1 + (p1AA ℤ).d x.u12.1 + (p1AA ℤ).d x.u21.1)) =
          aaProj R false true ((p1AA R).d (bcSpec (bcP1AAIso R) x.j2.1) + (p1AA R).d (bcSpec (bcP1AAIso R) x.u12.1) + (p1AA R).d (bcSpec (bcP1AAIso R) x.u21.1))
        simp only [bcP1AAIso_spec_aaProj, map_add, bcSpec_d (bcP1AAIso R)])
      (by
        change bcSpec (bcP1AAIso R) (aaProj ℤ true true ((p1AA ℤ).d x.u12.1)) =
          aaProj R true true ((p1AA R).d (bcSpec (bcP1AAIso R) x.u12.1))
        simp only [bcP1AAIso_spec_aaProj, bcSpec_d (bcP1AAIso R)])
      (by
        change bcSpec (bcP1AAIso R) (aaProj ℤ true true ((p1AA ℤ).d x.u21.1)) =
          aaProj R true true ((p1AA R).d (bcSpec (bcP1AAIso R) x.u21.1))
        simp only [bcP1AAIso_spec_aaProj, bcSpec_d (bcP1AAIso R)]))

lemma bcPSFwd_tmul (R : Type) [CommRing R] (r : R) (a : (puncturedSquareFD ℤ).toDGA.A) :
    (bcPSFwd R).toAlgebraHom (r ⊗ₜ[ℤ] (⟨a⟩ : AsRing (puncturedSquareFD ℤ).toDGA.A)) =
      r • bcPSSpecRing R a := by
  dsimp only [bcPSFwd, bcHomOfRingHom]
  rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, ← Algebra.smul_def]; rfl

/-- Strict base-change isomorphism `baseChangeDGA R (puncturedSquareFD ℤ) ≃ puncturedSquareFD R`. -/
def bcPSIso (R : Type) [CommRing R] :
    StrictDGAIso (baseChangeDGA R (puncturedSquareFD ℤ).toDGA) (puncturedSquareFD R).toDGA :=
  let sAA := bcSpec (bcP1AAIso R)
  let specRing := bcPSSpecRing R
  let fwd := bcPSFwd R
  let injComp (mk : (p1AA ℤ).A →+ PSAlg ℤ) : (p1AA R).A →ₗ[R] (baseChangeDGA R (puncturedSquareFD ℤ).toDGA).A :=
    (liftBCAdd (B := (puncturedSquareFD ℤ).toDGA) mk).comp (bcP1AAIso R).inv.toAlgebraHom.toLinearMap
  let mk0 : (p1AA ℤ).A →+ PSAlg ℤ :=
    { toFun := fun z ↦ ⟨PSAlg.aaSubMk ℤ false false z, 0, 0, 0, 0⟩
      map_zero' := PSAlg.ext_val (map_zero _) rfl rfl rfl rfl
      map_add' := fun u v ↦ PSAlg.ext_val (map_add _ _ _) (by simp) (by simp) (by simp) (by simp) }
  let mk1 : (p1AA ℤ).A →+ PSAlg ℤ :=
    { toFun := fun z ↦ ⟨0, PSAlg.aaSubMk ℤ true false z, 0, 0, 0⟩
      map_zero' := PSAlg.ext_val rfl (map_zero _) rfl rfl rfl
      map_add' := fun u v ↦ PSAlg.ext_val (by simp) (map_add _ _ _) (by simp) (by simp) (by simp) }
  let mk2 : (p1AA ℤ).A →+ PSAlg ℤ :=
    { toFun := fun z ↦ ⟨0, 0, PSAlg.aaSubMk ℤ false true z, 0, 0⟩
      map_zero' := PSAlg.ext_val rfl rfl (map_zero _) rfl rfl
      map_add' := fun u v ↦ PSAlg.ext_val (by simp) (by simp) (map_add _ _ _) (by simp) (by simp) }
  let mk12 : (p1AA ℤ).A →+ PSAlg ℤ :=
    { toFun := fun z ↦ ⟨0, 0, 0, PSAlg.aaSubMk ℤ true true z, 0⟩
      map_zero' := PSAlg.ext_val rfl rfl rfl (map_zero _) rfl
      map_add' := fun u v ↦ PSAlg.ext_val (by simp) (by simp) (by simp) (map_add _ _ _) (by simp) }
  let mk21 : (p1AA ℤ).A →+ PSAlg ℤ :=
    { toFun := fun z ↦ ⟨0, 0, 0, 0, PSAlg.aaSubMk ℤ true true z⟩
      map_zero' := PSAlg.ext_val rfl rfl rfl rfl (map_zero _)
      map_add' := fun u v ↦ PSAlg.ext_val (by simp) (by simp) (by simp) (by simp) (map_add _ _ _) }
  let invLin : PSAlg R →ₗ[R] (baseChangeDGA R (puncturedSquareFD ℤ).toDGA).A :=
    { toFun := fun x ↦
        injComp mk0 x.d0.1 + injComp mk1 x.j1.1 + injComp mk2 x.j2.1 +
          injComp mk12 x.u12.1 + injComp mk21 x.u21.1
      map_add' := fun x y ↦ by simp only [PSAlg.add_d0, PSAlg.add_j1, PSAlg.add_j2, PSAlg.add_u12,
        PSAlg.add_u21, Submodule.coe_add, map_add]; abel
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply, smul_add, PSAlg.smul_d0, PSAlg.smul_j1, PSAlg.smul_j2,
          PSAlg.smul_u12, PSAlg.smul_u21, Submodule.coe_smul_of_tower, map_smul] }
  have hfwd_tmul := bcPSFwd_tmul R
  StrictDGAIso.ofHom fwd invLin
    (fun x ↦ by
      refine bcDGA_induction (puncturedSquareFD ℤ).toDGA
        (P := fun u ↦ invLin (fwd.toAlgebraHom u) = u)
        (fun u v hu hv ↦ by simp only [map_add, hu, hv]) (fun r x ↦ ?_) x
      rw [hfwd_tmul, map_smul]
      change r • (injComp mk0 (sAA x.d0.1) + injComp mk1 (sAA x.j1.1) + injComp mk2 (sAA x.j2.1) +
          injComp mk12 (sAA x.u12.1) + injComp mk21 (sAA x.u21.1)) = _
      have hinj : ∀ (mk : (p1AA ℤ).A →+ PSAlg ℤ) (z : (p1AA ℤ).A),
          injComp mk (sAA z) = (1 : R) ⊗ₜ[ℤ] (⟨mk z⟩ : AsRing (PSAlg ℤ)) := fun mk z ↦ by
        change liftBCAdd (B := (puncturedSquareFD ℤ).toDGA) mk
          ((bcP1AAIso R).inv.toAlgebraHom (bcSpec (bcP1AAIso R) z)) = _
        rw [bcInv_spec, liftBCAdd_tmul]; rfl
      rw [hinj, hinj, hinj, hinj, hinj]
      simp only [← TensorProduct.tmul_add]
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      congr 1; apply AsRing.ext
      apply PSAlg.ext_val
      · change aaProj ℤ false false x.d0.1 + 0 + 0 + 0 + 0 = x.d0.1
        simp [aaProj_eq_self_of_mem ℤ x.d0.2]
      · change 0 + aaProj ℤ true false x.j1.1 + 0 + 0 + 0 = x.j1.1
        simp [aaProj_eq_self_of_mem ℤ x.j1.2]
      · change 0 + 0 + aaProj ℤ false true x.j2.1 + 0 + 0 = x.j2.1
        simp [aaProj_eq_self_of_mem ℤ x.j2.2]
      · change 0 + 0 + 0 + aaProj ℤ true true x.u12.1 + 0 = x.u12.1
        simp [aaProj_eq_self_of_mem ℤ x.u12.2]
      · change 0 + 0 + 0 + 0 + aaProj ℤ true true x.u21.1 = x.u21.1
        simp [aaProj_eq_self_of_mem ℤ x.u21.2])
    (fun y ↦ by
      have hcomp : ∀ (mk : (p1AA ℤ).A →+ PSAlg ℤ) (u : (baseChangeDGA R (p1AA ℤ)).A)
          (g : (p1AA R).A →ₗ[R] PSAlg R) (hg : ∀ z, specRing (mk z) = g (sAA z)),
          fwd.toAlgebraHom (liftBCAdd (B := (puncturedSquareFD ℤ).toDGA) mk u) =
            g ((bcP1AAIso R).fwd.toAlgebraHom u) := by
        intro mk u g hg
        refine bcDGA_induction (p1AA ℤ)
          (P := fun u' ↦ fwd.toAlgebraHom (liftBCAdd (B := (puncturedSquareFD ℤ).toDGA) mk u') =
            g ((bcP1AAIso R).fwd.toAlgebraHom u'))
          (fun u₁ u₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) (fun r z ↦ ?_) u
        rw [liftBCAdd_tmul, hfwd_tmul, bcFwd_tmul, map_smul]
        exact congrArg (r • ·) (hg z)
      have h0 : fwd.toAlgebraHom (injComp mk0 y.d0.1) = ⟨y.d0, 0, 0, 0, 0⟩ := by
        have h := hcomp mk0 ((bcP1AAIso R).inv.toAlgebraHom y.d0.1)
          { toFun := fun w ↦ ⟨PSAlg.aaSubMk R false false w, 0, 0, 0, 0⟩
            map_add' := fun _ _ ↦ PSAlg.ext_val (map_add _ _ _) (by simp) (by simp) (by simp) (by simp)
            map_smul' := fun _ _ ↦ PSAlg.ext_val (map_smul _ _ _) (by simp) (by simp) (by simp) (by simp) }
          (fun z ↦ PSAlg.ext_val (bcP1AAIso_spec_aaProj R false false z) (map_zero _) (map_zero _) (map_zero _) (map_zero _))
        rw [(bcP1AAIso R).right_inv] at h
        exact h.trans (PSAlg.ext_val (aaProj_eq_self_of_mem R y.d0.2) rfl rfl rfl rfl)
      have h1 : fwd.toAlgebraHom (injComp mk1 y.j1.1) = ⟨0, y.j1, 0, 0, 0⟩ := by
        have h := hcomp mk1 ((bcP1AAIso R).inv.toAlgebraHom y.j1.1)
          { toFun := fun w ↦ ⟨0, PSAlg.aaSubMk R true false w, 0, 0, 0⟩
            map_add' := fun _ _ ↦ PSAlg.ext_val (by simp) (map_add _ _ _) (by simp) (by simp) (by simp)
            map_smul' := fun _ _ ↦ PSAlg.ext_val (by simp) (map_smul _ _ _) (by simp) (by simp) (by simp) }
          (fun z ↦ PSAlg.ext_val (map_zero _) (bcP1AAIso_spec_aaProj R true false z) (map_zero _) (map_zero _) (map_zero _))
        rw [(bcP1AAIso R).right_inv] at h
        exact h.trans (PSAlg.ext_val rfl (aaProj_eq_self_of_mem R y.j1.2) rfl rfl rfl)
      have h2 : fwd.toAlgebraHom (injComp mk2 y.j2.1) = ⟨0, 0, y.j2, 0, 0⟩ := by
        have h := hcomp mk2 ((bcP1AAIso R).inv.toAlgebraHom y.j2.1)
          { toFun := fun w ↦ ⟨0, 0, PSAlg.aaSubMk R false true w, 0, 0⟩
            map_add' := fun _ _ ↦ PSAlg.ext_val (by simp) (by simp) (map_add _ _ _) (by simp) (by simp)
            map_smul' := fun _ _ ↦ PSAlg.ext_val (by simp) (by simp) (map_smul _ _ _) (by simp) (by simp) }
          (fun z ↦ PSAlg.ext_val (map_zero _) (map_zero _) (bcP1AAIso_spec_aaProj R false true z) (map_zero _) (map_zero _))
        rw [(bcP1AAIso R).right_inv] at h
        exact h.trans (PSAlg.ext_val rfl rfl (aaProj_eq_self_of_mem R y.j2.2) rfl rfl)
      have h12 : fwd.toAlgebraHom (injComp mk12 y.u12.1) = ⟨0, 0, 0, y.u12, 0⟩ := by
        have h := hcomp mk12 ((bcP1AAIso R).inv.toAlgebraHom y.u12.1)
          { toFun := fun w ↦ ⟨0, 0, 0, PSAlg.aaSubMk R true true w, 0⟩
            map_add' := fun _ _ ↦ PSAlg.ext_val (by simp) (by simp) (by simp) (map_add _ _ _) (by simp)
            map_smul' := fun _ _ ↦ PSAlg.ext_val (by simp) (by simp) (by simp) (map_smul _ _ _) (by simp) }
          (fun z ↦ PSAlg.ext_val (map_zero _) (map_zero _) (map_zero _) (bcP1AAIso_spec_aaProj R true true z) (map_zero _))
        rw [(bcP1AAIso R).right_inv] at h
        exact h.trans (PSAlg.ext_val rfl rfl rfl (aaProj_eq_self_of_mem R y.u12.2) rfl)
      have h21 : fwd.toAlgebraHom (injComp mk21 y.u21.1) = ⟨0, 0, 0, 0, y.u21⟩ := by
        have h := hcomp mk21 ((bcP1AAIso R).inv.toAlgebraHom y.u21.1)
          { toFun := fun w ↦ ⟨0, 0, 0, 0, PSAlg.aaSubMk R true true w⟩
            map_add' := fun _ _ ↦ PSAlg.ext_val (by simp) (by simp) (by simp) (by simp) (map_add _ _ _)
            map_smul' := fun _ _ ↦ PSAlg.ext_val (by simp) (by simp) (by simp) (by simp) (map_smul _ _ _) }
          (fun z ↦ PSAlg.ext_val (map_zero _) (map_zero _) (map_zero _) (map_zero _) (bcP1AAIso_spec_aaProj R true true z))
        rw [(bcP1AAIso R).right_inv] at h
        exact h.trans (PSAlg.ext_val rfl rfl rfl rfl (aaProj_eq_self_of_mem R y.u21.2))
      change fwd.toAlgebraHom (injComp mk0 y.d0.1 + injComp mk1 y.j1.1 + injComp mk2 y.j2.1 +
          injComp mk12 y.u12.1 + injComp mk21 y.u21.1) = y
      simp only [map_add, h0, h1, h2, h12, h21]
      apply PSAlg.ext_val
      · change y.d0.1 + 0 + 0 + 0 + 0 = y.d0.1; simp
      · change 0 + y.j1.1 + 0 + 0 + 0 = y.j1.1; simp
      · change 0 + 0 + y.j2.1 + 0 + 0 = y.j2.1; simp
      · change 0 + 0 + 0 + y.u12.1 + 0 = y.u12.1; simp
      · change 0 + 0 + 0 + 0 + y.u21.1 = y.u21.1; simp)

lemma bcPSIso_spec_vals (R : Type) [CommRing R] (x : PSAlg ℤ) :
    (bcSpec (bcPSIso R) x).d0.1 = bcSpec (bcP1AAIso R) x.d0.1 ∧
    (bcSpec (bcPSIso R) x).j1.1 = bcSpec (bcP1AAIso R) x.j1.1 ∧
    (bcSpec (bcPSIso R) x).j2.1 = bcSpec (bcP1AAIso R) x.j2.1 ∧
    (bcSpec (bcPSIso R) x).u12.1 = bcSpec (bcP1AAIso R) x.u12.1 ∧
    (bcSpec (bcPSIso R) x).u21.1 = bcSpec (bcP1AAIso R) x.u21.1 := by
  have h : bcSpec (bcPSIso R) x = bcPSSpecRing R x := by
    change (bcPSFwd R).toAlgebraHom ((1 : R) ⊗ₜ[ℤ] (⟨x⟩ : AsRing (PSAlg ℤ))) = bcPSSpecRing R x
    rw [bcPSFwd_tmul, one_smul]
  rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

lemma bcPSIso_spec_psProjAA (R : Type) [CommRing R] (x : (puncturedSquareFD ℤ).toDGA.A) :
    bcSpec (bcP1AAIso R) ((psProjAA ℤ).toAlgebraHom x) =
      (psProjAA R).toAlgebraHom (bcSpec (bcPSIso R) x) := by
  obtain ⟨h0, h1, h2, h12, h21⟩ := bcPSIso_spec_vals R x
  change bcSpec (bcP1AAIso R) (x.d0.1 + x.j1.1 + x.j2.1 + x.u12.1 + x.u21.1) =
    (bcSpec (bcPSIso R) x).d0.1 + (bcSpec (bcPSIso R) x).j1.1 + (bcSpec (bcPSIso R) x).j2.1 +
      (bcSpec (bcPSIso R) x).u12.1 + (bcSpec (bcPSIso R) x).u21.1
  simp only [map_add, h0, h1, h2, h12, h21]

lemma bcPSIso_spec_p1Slice (R : Type) [CommRing R] (j₀ : Fin 8) (a : (p1PinFD ℤ).toDGA.A) :
    bcSpec (bcPSIso R) ((p1Slice ℤ j₀).toLinearMap a) =
      (p1Slice R j₀).toLinearMap (bcSpec (bcP1PinIso R) a) := by
  obtain ⟨h0, h1, h2, h12, h21⟩ := bcPSIso_spec_vals R ((p1Slice ℤ j₀).toLinearMap a)
  have hf : ∀ (S : Type) [CommRing S],
      (p1ForgetHom S).toAlgebraHom ((p1DiagFD S).idem (j₀ : Fin (p1DiagFD S).numVertices)) =
        (vertexIdempotent S (P1V.of true j₀) : pathAlgebra S (P1V true)) := fun S _ ↦
    p1ForgetAlgHom_vertexIdempotent S (P1V.of false j₀)
  have hid : bcSpec (bcP1PinIso R) (vertexIdempotent ℤ (P1V.of true j₀) : pathAlgebra ℤ (P1V true)) =
      (vertexIdempotent R (P1V.of true j₀) : pathAlgebra R (P1V true)) := by
    rw [vertexIdempotent_eq_ofPath, vertexIdempotent_eq_ofPath, bcP1PinIso_spec_ofPath]
  have haa : bcSpec (bcP1AAIso R) (GradedTensorProduct.of ℤ (p1PinFD ℤ).toDGA.grading
        (p1PinFD ℤ).toDGA.grading (a ⊗ₜ[ℤ] (vertexIdempotent ℤ (P1V.of true j₀) : pathAlgebra ℤ (P1V true)))) =
      GradedTensorProduct.of R (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
        (bcSpec (bcP1PinIso R) a ⊗ₜ[R] (vertexIdempotent R (P1V.of true j₀) : pathAlgebra R (P1V true))) := by
    dsimp only [bcP1AAIso]; rw [bcTensorDGA_spec_tmul, hid]
  apply PSAlg.ext_val
  · rw [h0]
    change bcSpec (bcP1AAIso R) (aaProj ℤ false false ((tensorHomPair _ _).toAlgebraHom _)) =
      aaProj R false false ((tensorHomPair _ _).toAlgebraHom _)
    rw [tensorHomPair_tmul, tensorHomPair_tmul]
    simp only [DifferentialGradedAlgebra.idHom_toAlgebraHom, AlgHom.id_apply, hf]
    rw [bcP1AAIso_spec_aaProj]; exact congrArg (aaProj R false false) haa
  · rw [h1]
    change bcSpec (bcP1AAIso R) (aaProj ℤ true false ((tensorHomPair _ _).toAlgebraHom _)) =
      aaProj R true false ((tensorHomPair _ _).toAlgebraHom _)
    rw [tensorHomPair_tmul, tensorHomPair_tmul]
    simp only [DifferentialGradedAlgebra.idHom_toAlgebraHom, AlgHom.id_apply, hf]
    rw [bcP1AAIso_spec_aaProj]; exact congrArg (aaProj R true false) haa
  · rw [h2]; exact map_zero _
  · rw [h12]; exact map_zero _
  · rw [h21]; exact map_zero _

lemma bcEnv_spec_p1SliceEnv (R : Type) [CommRing R] (u : (E (p1PinFD ℤ).toDGA).A) :
    bcSpec (bcEnvDGA (bcPSIso R)) ((p1SliceEnv ℤ).toLinearMap u) =
      (p1SliceEnv R).toLinearMap (bcSpec (bcEnvDGA (bcP1PinIso R)) u) := by
  induction u using induction_pt (p1PinFD ℤ).toDGA with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ a₁ a₂ _ _ =>
    rw [show (p1SliceEnv ℤ).toLinearMap (pt (p1PinFD ℤ).toDGA a₁ a₂) =
        pt (puncturedSquareFD ℤ).toDGA ((p1Slice ℤ 4).toLinearMap a₁) ((p1Slice ℤ 5).toLinearMap a₂) from
        liftE_pt _ _ a₁ a₂,
      bcEnvDGA_spec_pt, bcEnvDGA_spec_pt, bcPSIso_spec_p1Slice, bcPSIso_spec_p1Slice]
    dsimp only [p1SliceEnv, envPairMap]; rw [liftE_pt]; rfl

lemma bcPSIso_spec_psOmega (R : Type) [CommRing R] :
    bcSpec (bcPSIso R) (psOmega ℤ) = psOmega R := by
  have heta : bcSpec (bcP1PinIso R) (p1Eta ℤ) = p1Eta R := by
    simp only [p1Eta, ofArrow_eq_ofPath]; exact bcP1PinIso_spec_ofPath R _
  have h1 : bcSpec (bcPSIso R) (psEta1 ℤ) = psEta1 R := by
    obtain ⟨h0, h1, h2, h12, h21⟩ := bcPSIso_spec_vals R (psEta1 ℤ)
    apply PSAlg.ext_val
    · rw [h0]; exact map_zero _
    · rw [h1]
      change bcSpec (bcP1AAIso R) (GradedTensorProduct.of ℤ _ _ (p1Eta ℤ ⊗ₜ[ℤ] (1 : (p1PinFD ℤ).toDGA.A))) =
        GradedTensorProduct.of R _ _ (p1Eta R ⊗ₜ[R] (1 : (p1PinFD R).toDGA.A))
      dsimp only [bcP1AAIso]; rw [bcTensorDGA_spec_tmul, heta, map_one]
    · rw [h2]; exact map_zero _
    · rw [h12]; exact map_zero _
    · rw [h21]; exact map_zero _
  have h2 : bcSpec (bcPSIso R) (psEta2 ℤ) = psEta2 R := by
    obtain ⟨h0, h1, h2, h12, h21⟩ := bcPSIso_spec_vals R (psEta2 ℤ)
    apply PSAlg.ext_val
    · rw [h0]; exact map_zero _
    · rw [h1]; exact map_zero _
    · rw [h2]
      change bcSpec (bcP1AAIso R) (GradedTensorProduct.of ℤ _ _ ((1 : (p1PinFD ℤ).toDGA.A) ⊗ₜ[ℤ] p1Eta ℤ)) =
        GradedTensorProduct.of R _ _ ((1 : (p1PinFD R).toDGA.A) ⊗ₜ[R] p1Eta R)
      dsimp only [bcP1AAIso]; rw [bcTensorDGA_spec_tmul, heta, map_one]
    · rw [h12]; exact map_zero _
    · rw [h21]; exact map_zero _
  simp only [psOmega, map_add, map_mul, h1, h2]

lemma bcEnv_spec_foxDeriv (R : Type) [CommRing R] (β : P1Arrow) (a : (p1PinFD ℤ).toDGA.A) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver true
    letI : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
    bcSpec (bcEnvDGA (bcP1PinIso R)) (foxDeriv (p1Data ℤ true).toQuiverDGData β a) =
      foxDeriv (p1Data R true).toQuiverDGData β (bcSpec (bcP1PinIso R) a) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver true
  let : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
  induction a using TauCeti.PathAlgebra.induction_linear with
  | zero => simp [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single q z =>
    rw [single_eq_smul_ofPath, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    congr 1
    rcases q with ⟨i, j, p⟩
    rw [bcP1PinIso_spec_ofPath, foxDeriv_ofPath, foxDeriv_ofPath]
    induction p with
    | nil => exact map_zero _
    | @cons k j p e ih =>
      dsimp only [foxPath]
      have hpt : ∀ (a₁ a₂ : (p1PinFD ℤ).toDGA.A),
          bcSpec (bcEnvDGA (bcP1PinIso R)) (pt (p1Data ℤ true).toQuiverDGData.algebra a₁ a₂) =
            pt (p1Data R true).toQuiverDGData.algebra (bcSpec (bcP1PinIso R) a₁) (bcSpec (bcP1PinIso R) a₂) :=
        fun a₁ a₂ ↦ bcEnvDGA_spec_pt (bcP1PinIso R) a₁ a₂
      have htail : bcSpec (bcEnvDGA (bcP1PinIso R))
          ((((p1Data ℤ true).toQuiverDGData.degree e *
              p.addWeight (p1Data ℤ true).toQuiverDGData.degree).negOnePow : ℤ) •
            (foxPath (p1Data ℤ true).toQuiverDGData β p *
              pt (p1Data ℤ true).toQuiverDGData.algebra (ofArrow (k := ℤ) e) 1)) =
          (((p1Data R true).toQuiverDGData.degree e *
              p.addWeight (p1Data R true).toQuiverDGData.degree).negOnePow : ℤ) •
            (foxPath (p1Data R true).toQuiverDGData β p *
              pt (p1Data R true).toQuiverDGData.algebra (ofArrow (k := R) e) 1) := by
        rw [map_zsmul, map_mul, ih, hpt, map_one,
          ofArrow_eq_ofPath, ofArrow_eq_ofPath, bcP1PinIso_spec_ofPath]; rfl
      split_ifs
      · rw [map_add, htail, hpt, vertexIdempotent_eq_ofPath,
          vertexIdempotent_eq_ofPath, bcP1PinIso_spec_ofPath, bcP1PinIso_spec_ofPath]
      · exact htail

lemma bcEnv_spec_envSwapLin (R : Type) [CommRing R] (u : (E (p1PinFD ℤ).toDGA).A) :
    bcSpec (bcEnvDGA (bcP1PinIso R)) (envSwapLin (p1PinFD ℤ).toDGA u) =
      envSwapLin (p1PinFD R).toDGA (bcSpec (bcEnvDGA (bcP1PinIso R)) u) := by
  induction u using induction_pt (p1PinFD ℤ).toDGA with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt p q a b ha hb =>
    rw [envSwapLin_pt (p1PinFD ℤ).toDGA ha hb, map_zsmul, bcEnvDGA_spec_pt, bcEnvDGA_spec_pt,
      envSwapLin_pt (p1PinFD R).toDGA (bcSpec_mem (bcP1PinIso R) ha) (bcSpec_mem (bcP1PinIso R) hb)]

lemma bcEnv_spec_p1DiagRes_delta (R : Type) [CommRing R] (s t : P1DiagIdx) :
    bcSpec (bcEnvDGA (bcP1PinIso R)) ((p1DiagResData ℤ).δ s t) = (p1DiagResData R).δ s t := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver true
  let : ∀ i j : Fin 8, DecidableEq (i ⟶ j) := fun i j ↦ inferInstanceAs (DecidableEq (P1DiagHom true i j))
  rcases s with v | β <;> rcases t with w | α
  · exact map_zero _
  · change bcSpec (bcEnvDGA (bcP1PinIso R)) (diagVertCoeff (p1Data ℤ true).toQuiverDGData v α) =
      diagVertCoeff (p1Data R true).toQuiverDGData v α
    dsimp only [diagVertCoeff]
    rw [map_sub]
    have hpt : ∀ (a₁ a₂ : (p1PinFD ℤ).toDGA.A),
        bcSpec (bcEnvDGA (bcP1PinIso R)) (pt (p1Data ℤ true).toQuiverDGData.algebra a₁ a₂) =
          pt (p1Data R true).toQuiverDGData.algebra (bcSpec (bcP1PinIso R) a₁) (bcSpec (bcP1PinIso R) a₂) :=
      fun a₁ a₂ ↦ bcEnvDGA_spec_pt (bcP1PinIso R) a₁ a₂
    congr 1 <;> split_ifs
    · rw [hpt, vertexIdempotent_eq_ofPath, vertexIdempotent_eq_ofPath,
        ofArrow_eq_ofPath, ofArrow_eq_ofPath, bcP1PinIso_spec_ofPath, bcP1PinIso_spec_ofPath]
    · exact map_zero _
    · rw [hpt, vertexIdempotent_eq_ofPath, vertexIdempotent_eq_ofPath,
        ofArrow_eq_ofPath, ofArrow_eq_ofPath, bcP1PinIso_spec_ofPath, bcP1PinIso_spec_ofPath]
    · exact map_zero _
  · exact map_zero _
  · change bcSpec (bcEnvDGA (bcP1PinIso R)) (-foxDeriv (p1Data ℤ true).toQuiverDGData β
        ((p1PinFD ℤ).toDGA.d (ofArrow (k := ℤ) α.2.2))) =
      -foxDeriv (p1Data R true).toQuiverDGData β ((p1PinFD R).toDGA.d (ofArrow (k := R) α.2.2))
    rw [map_neg, bcEnv_spec_foxDeriv, bcSpec_d (bcP1PinIso R),
      ofArrow_eq_ofPath, ofArrow_eq_ofPath, bcP1PinIso_spec_ofPath]

lemma bcEnv_spec_p1DiagResDual_delta (R : Type) [CommRing R] (s t : P1DiagIdx) :
    bcSpec (bcEnvDGA (bcP1PinIso R)) ((p1DiagResDualData ℤ).δ s t) = (p1DiagResDualData R).δ s t := by
  change bcSpec (bcEnvDGA (bcP1PinIso R))
      (envSwapLin (p1PinFD ℤ).toDGA ((rev (E (p1PinFD ℤ).toDGA)).symm
        (-((((p1DiagResData ℤ).deg s * (1 + (p1DiagResData ℤ).deg t)).negOnePow : ℤ) •
          rev (E (p1PinFD ℤ).toDGA) ((p1DiagResData ℤ).δ t s))))) =
    envSwapLin (p1PinFD R).toDGA ((rev (E (p1PinFD R).toDGA)).symm
      (-((((p1DiagResData R).deg s * (1 + (p1DiagResData R).deg t)).negOnePow : ℤ) •
        rev (E (p1PinFD R).toDGA) ((p1DiagResData R).δ t s))))
  simp only [map_neg, map_zsmul, LinearEquiv.symm_apply_apply, bcEnv_spec_envSwapLin,
    bcEnv_spec_p1DiagRes_delta]
  rcases s with _ | _ <;> rcases t with _ | _ <;> rfl

lemma bcEnv_spec_crossingKData_f (R : Type) [CommRing R] (s : CrossingKIdx) :
    bcSpec (bcEnvDGA (bcPSIso R)) ((crossingKData ℤ).f s) = (crossingKData R).f s := by
  change bcSpec (bcEnvDGA (bcPSIso R)) ((p1SliceEnv ℤ).toLinearMap ((p1ConeData ℤ).f s)) =
    (p1SliceEnv R).toLinearMap ((p1ConeData R).f s)
  rw [bcEnv_spec_p1SliceEnv]
  congr 1
  change bcSpec (bcEnvDGA (bcP1PinIso R)) (pt (p1PinFD ℤ).toDGA
      ((p1PinFD ℤ).idem (crossingKLeft1 s : Fin (p1PinFD ℤ).numVertices))
      ((p1PinFD ℤ).idem (crossingKRight1 s : Fin (p1PinFD ℤ).numVertices))) = _
  rw [bcEnvDGA_spec_pt]
  congr 1
  · change bcSpec (bcP1PinIso R) (vertexIdempotent ℤ (P1V.of true (crossingKLeft1 s)) : pathAlgebra ℤ (P1V true)) =
      (vertexIdempotent R (P1V.of true (crossingKLeft1 s)) : pathAlgebra R (P1V true))
    rw [vertexIdempotent_eq_ofPath, vertexIdempotent_eq_ofPath, bcP1PinIso_spec_ofPath]
  · change bcSpec (bcP1PinIso R) (vertexIdempotent ℤ (P1V.of true (crossingKRight1 s)) : pathAlgebra ℤ (P1V true)) =
      (vertexIdempotent R (P1V.of true (crossingKRight1 s)) : pathAlgebra R (P1V true))
    rw [vertexIdempotent_eq_ofPath, vertexIdempotent_eq_ofPath, bcP1PinIso_spec_ofPath]

lemma bcEnv_spec_crossingKData_delta (R : Type) [CommRing R] (s t : CrossingKIdx) :
    bcSpec (bcEnvDGA (bcPSIso R)) ((crossingKData ℤ).δ s t) = (crossingKData R).δ s t := by
  change bcSpec (bcEnvDGA (bcPSIso R)) ((p1SliceEnv ℤ).toLinearMap ((p1ConeData ℤ).δ s t)) =
    (p1SliceEnv R).toLinearMap ((p1ConeData R).δ s t)
  rw [bcEnv_spec_p1SliceEnv]
  congr 1
  have hid : ∀ v : Fin 8,
      bcSpec (bcP1PinIso R) ((p1PinFD ℤ).idem (v : Fin (p1PinFD ℤ).numVertices)) =
        (p1PinFD R).idem (v : Fin (p1PinFD R).numVertices) := fun v ↦ by
    change bcSpec (bcP1PinIso R) (vertexIdempotent ℤ (P1V.of true v) : pathAlgebra ℤ (P1V true)) =
      (vertexIdempotent R (P1V.of true v) : pathAlgebra R (P1V true))
    rw [vertexIdempotent_eq_ofPath, vertexIdempotent_eq_ofPath, bcP1PinIso_spec_ofPath]
  have hp1t : bcSpec (bcP1PinIso R) (p1T ℤ) = p1T R := by
    simp only [p1T, at_, pA, ofArrow_eq_ofPath]; exact bcP1PinIso_spec_ofPath R _
  cases s <;> cases t <;> dsimp only [p1ConeData, shiftTwistData] <;> try exact map_zero _
  · rw [bcEnvDGA_spec_pt, hp1t, hid]
  · split_ifs
    · rw [map_neg, show (p1PtData ℤ 5 5 0).f .unit = pt _ _ _ from rfl, bcEnvDGA_spec_pt, hid]; rfl
    · exact map_zero _
  · rw [map_zsmul, bcEnv_spec_p1DiagResDual_delta]
  · split_ifs
    · rw [bcEnvDGA_spec_pt, hp1t]
    · exact map_zero _
  · rw [map_zsmul, bcEnv_spec_p1DiagRes_delta]
  · split_ifs
    · rw [show (p1PtData ℤ 5 5 0).f .unit = pt _ _ _ from rfl, bcEnvDGA_spec_pt, hid]; rfl
    · exact map_zero _
  · rw [map_zsmul, bcEnv_spec_p1DiagResDual_delta]
  · split_ifs
    · rw [bcEnvDGA_spec_pt, hp1t]
    · exact map_zero _
  · rw [map_zsmul, bcEnv_spec_p1DiagRes_delta]
  · split_ifs
    · rw [show (p1PtData ℤ 5 5 0).f .unit = pt _ _ _ from rfl, bcEnvDGA_spec_pt, hid]; rfl
    · exact map_zero _
  · rw [map_zsmul, bcEnv_spec_p1DiagResDual_delta]
  · split_ifs
    · rw [show (p1PtData ℤ 5 4 0).f .unit = pt _ _ _ from rfl, bcEnvDGA_spec_pt, hid, hid]; rfl
    · exact map_zero _

/-- Additive specialization `crossingKMod ℤ →+ crossingKMod R`. -/
def bcSpecK (R : Type) [CommRing R] :
    (crossingKBim ℤ).rightModule.M →+ (crossingKBim R).rightModule.M where
  toFun x :=
    let _ := (crossingKMod R).rmodule
    ∑ i : CrossingKIdx, op (bcSpec (bcEnvDGA (bcPSIso R)) (ent (crossingKData ℤ) x i)) •
      gen (crossingKData R) i
  map_zero' := by
    let _ := (crossingKMod R).rmodule
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [show ent (crossingKData ℤ) 0 i = 0 from rfl, map_zero, MulOpposite.op_zero, zero_smul]
  map_add' x y := by
    let _ := (crossingKMod R).rmodule
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show ent (crossingKData ℤ) (x + y) i = ent (crossingKData ℤ) x i + ent (crossingKData ℤ) y i from rfl,
        map_add, MulOpposite.op_add, add_smul]

lemma bcSpecK_ent (R : Type) [CommRing R] (x : (crossingKMod ℤ).M) (j : CrossingKIdx) :
    ent (crossingKData R) (bcSpecK R x) j =
      bcSpec (bcEnvDGA (bcPSIso R)) (ent (crossingKData ℤ) x j) := by
  let _ := (crossingKMod R).rmodule
  change ent (crossingKData R) (∑ i : CrossingKIdx, _) j = _
  rw [ent_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · rw [ent_smul, ent_gen, Pi.single_eq_same, ← bcEnv_spec_crossingKData_f R j, ← map_mul]
    exact congrArg (bcSpec (bcEnvDGA (bcPSIso R))) (f_ent (crossingKData ℤ) x j)
  · intro i _ hij
    rw [ent_smul, ent_gen, Pi.single_eq_of_ne hij.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma bcSpecK_mem (R : Type) [CommRing R] (n : ℤ) (x : (crossingKMod ℤ).M)
    (hx : x ∈ (crossingKMod ℤ).grading n) :
    bcSpecK R x ∈ (crossingKMod R).grading n := by
  intro j
  change ent (crossingKData R) (bcSpecK R x) j ∈ _
  rw [bcSpecK_ent]
  have hdeg : (crossingKData R).deg j = (crossingKData ℤ).deg j := by
    cases j with
    | xy | yy | b5 => rfl
    | b0 s | b1 s | b2 s | b3 s | b4 s => rcases s with _ | _ <;> rfl
  rw [hdeg]
  exact bcSpec_mem (bcEnvDGA (bcPSIso R)) (hx j)

lemma bcSpecK_d (R : Type) [CommRing R] (x : (crossingKMod ℤ).M) :
    bcSpecK R ((crossingKMod ℤ).d x) = (crossingKMod R).d (bcSpecK R x) := by
  apply ent_ext; funext j
  rw [bcSpecK_ent, ent_d, ent_d, map_add, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, bcEnv_spec_crossingKData_delta R j i, bcSpecK_ent]
  · have hdeg : (crossingKData R).deg j = (crossingKData ℤ).deg j := by
      cases j with
      | xy | yy | b5 => rfl
      | b0 s | b1 s | b2 s | b3 s | b4 s => rcases s with _ | _ <;> rfl
    simp only [TwistCol.sgn, hdeg, map_zsmul, bcSpec_d (bcEnvDGA (bcPSIso R))]
    rw [bcSpecK_ent]

lemma bcSpecK_right (R : Type) [CommRing R] (c : (puncturedSquareFD ℤ).toDGA.A)
    (x : (crossingKBim ℤ).rightModule.M) :
    let _ := (crossingKBim ℤ).rightModule.rmodule
    let _ := (crossingKBim R).rightModule.rmodule
    bcSpecK R (op c • x) = op (bcSpec (bcPSIso R) c) • bcSpecK R x := by
  let _ := (crossingKBim ℤ).rightModule.rmodule
  let _ := (crossingKBim R).rightModule.rmodule
  apply ent_ext; funext j
  rw [bcSpecK_ent]
  have h1 : ent (crossingKData ℤ) (op c • x) j =
      ent (crossingKData ℤ) x j * pt (puncturedSquareFD ℤ).toDGA 1 c := by
    change ent (crossingKData ℤ) (rightMulLin (bimOf (crossingKMod ℤ)).rightModule c x) j = _
    rw [bimOf_rightMul (crossingKMod ℤ) c x, ent_smul]
    rw [envT, opp_symm_one, pt_def, lo_one]
  have h2 : ent (crossingKData R) (op (bcSpec (bcPSIso R) c) • bcSpecK R x) j =
      ent (crossingKData R) (bcSpecK R x) j * pt (puncturedSquareFD R).toDGA 1 (bcSpec (bcPSIso R) c) := by
    change ent (crossingKData R)
      (rightMulLin (bimOf (crossingKMod R)).rightModule (bcSpec (bcPSIso R) c) (bcSpecK R x)) j = _
    rw [bimOf_rightMul (crossingKMod R) (bcSpec (bcPSIso R) c) (bcSpecK R x), ent_smul]
    rw [envT, opp_symm_one, pt_def, lo_one]
  rw [h1, h2, map_mul, bcSpecK_ent, bcEnvDGA_spec_pt, map_one]

lemma bcSpecK_left (R : Type) [CommRing R] (c : (puncturedSquareFD ℤ).toDGA.A)
    (x : (crossingKBim ℤ).rightModule.M) :
    bcSpecK R (SquareZeroExtCarrier.leftAct (J := crossingKBim ℤ) c x) =
      SquareZeroExtCarrier.leftAct (J := crossingKBim R) (bcSpec (bcPSIso R) c) (bcSpecK R x) := by
  induction c using DirectSum.Decomposition.inductionOn (puncturedSquareFD ℤ).toDGA.grading with
  | zero =>
    rw [SquareZeroExtCarrier.leftAct_zero_left, map_zero, map_zero,
      SquareZeroExtCarrier.leftAct_zero_left]
  | add c₁ c₂ h₁ h₂ =>
    rw [SquareZeroExtCarrier.leftAct_add_left, map_add, map_add,
      SquareZeroExtCarrier.leftAct_add_left, h₁, h₂]
  | @homogeneous r c =>
  induction x using DirectSum.Decomposition.inductionOn (crossingKBim ℤ).rightModule.grading with
  | zero =>
    rw [SquareZeroExtCarrier.leftAct_zero_right, map_zero (bcSpecK R),
      SquareZeroExtCarrier.leftAct_zero_right]
  | add x₁ x₂ h₁ h₂ =>
    rw [SquareZeroExtCarrier.leftAct_add_right, map_add, map_add,
      SquareZeroExtCarrier.leftAct_add_right, h₁, h₂]
  | @homogeneous q x =>
    let x' : (crossingKMod ℤ).M := x.1
    let y' : (crossingKMod R).M := bcSpecK R x'
    have hL : SquareZeroExtCarrier.leftAct (J := crossingKBim ℤ) c.1 x.1 =
        (r * q).negOnePow • (let _ := (crossingKMod ℤ).rmodule
          op (pt (puncturedSquareFD ℤ).toDGA c.1 1) • x') :=
      bimOf_leftAction (crossingKMod ℤ) c x.2
    have hR : SquareZeroExtCarrier.leftAct (J := crossingKBim R) (bcSpec (bcPSIso R) c.1) y' =
        (r * q).negOnePow • (let _ := (crossingKMod R).rmodule
          op (pt (puncturedSquareFD R).toDGA (bcSpec (bcPSIso R) c.1) 1) • y') :=
      bimOf_leftAction (crossingKMod R) ⟨bcSpec (bcPSIso R) c.1, bcSpec_mem (bcPSIso R) c.2⟩
        (bcSpecK_mem R q x.1 x.2)
    rw [hL, hR]
    let _ := (crossingKMod ℤ).rmodule; let _ := (crossingKMod R).rmodule
    rw [Units.smul_def, Units.smul_def, map_zsmul (bcSpecK R)]
    congr 1
    apply ent_ext; funext j
    rw [bcSpecK_ent, ent_smul, ent_smul, map_mul, bcSpecK_ent, bcEnvDGA_spec_pt, map_one]

lemma bcPSIso_spec_crossingOmegaMap (R : Type) [CommRing R] (x : (crossingKBim ℤ).rightModule.M) :
    bcSpec (bcPSIso R) (crossingOmegaMap ℤ x) = crossingOmegaMap R (bcSpecK R x) := by
  change bcSpec (bcPSIso R) (envSandwich ℤ _ (psOmega ℤ) (ent (crossingKData ℤ) x .xy)) =
    envSandwich R _ (psOmega R) (ent (crossingKData R) (bcSpecK R x) .xy)
  rw [bcSpecK_ent]
  induction ent (crossingKData ℤ) x .xy using induction_pt (puncturedSquareFD ℤ).toDGA with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  | hpt _ _ c₁ c₂ _ _ =>
    rw [envSandwich_pt, bcEnvDGA_spec_pt, envSandwich_pt, map_mul, map_mul, bcPSIso_spec_psOmega]

/-- Specialization ring hom `(crossingFD ℤ).toDGA.A →+* (crossingFD R).toDGA.A`. -/
def bcCrossingSpecRing (R : Type) [CommRing R] :
    (crossingFD ℤ).toDGA.A →+* (crossingFD R).toDGA.A where
  toFun x := ⟨bcSpec (bcPSIso R) x.fst, bcSpecK R x.snd⟩
  map_zero' := SquareZeroExtCarrier.ext (map_zero _) (map_zero _)
  map_one' := SquareZeroExtCarrier.ext (map_one _) (map_zero _)
  map_add' x y := SquareZeroExtCarrier.ext (map_add _ _ _) (map_add _ _ _)
  map_mul' x y := SquareZeroExtCarrier.ext (map_mul _ _ _) (by
    let _ := (crossingKBim ℤ).rightModule.rmodule
    let _ := (crossingKBim R).rightModule.rmodule
    change bcSpecK R (SquareZeroExtCarrier.leftAct (J := crossingKBim ℤ) x.fst y.snd +
        op y.fst • x.snd) =
      SquareZeroExtCarrier.leftAct (J := crossingKBim R) (bcSpec (bcPSIso R) x.fst) (bcSpecK R y.snd) +
        op (bcSpec (bcPSIso R) y.fst) • bcSpecK R x.snd
    rw [map_add, bcSpecK_left, bcSpecK_right])

def bcCrossingFwd (R : Type) [CommRing R] :
    (baseChangeDGA R (crossingFD ℤ).toDGA).Hom (crossingFD R).toDGA :=
  bcHomOfRingHom (bcCrossingSpecRing R)
    (fun n x hx ↦ ⟨bcSpec_mem (bcPSIso R) hx.1, bcSpecK_mem R n x.snd hx.2⟩)
    (fun x ↦ SquareZeroExtCarrier.ext
      (by
        change bcSpec (bcPSIso R) ((puncturedSquareFD ℤ).toDGA.d x.fst + crossingOmegaMap ℤ x.snd) =
          (puncturedSquareFD R).toDGA.d (bcSpec (bcPSIso R) x.fst) + crossingOmegaMap R (bcSpecK R x.snd)
        rw [map_add, bcSpec_d (bcPSIso R), bcPSIso_spec_crossingOmegaMap])
      (bcSpecK_d R x.snd))

/-- Strict base-change isomorphism `baseChangeDGA R (crossingFD ℤ).toDGA ≃ (crossingFD R).toDGA`. -/
def bcCrossingIso (R : Type) [CommRing R] :
    StrictDGAIso (baseChangeDGA R (crossingFD ℤ).toDGA) (crossingFD R).toDGA :=
  let sC := bcSpec (bcPSIso R)
  let sEC := bcSpec (bcEnvDGA (bcPSIso R))
  let fwd := bcCrossingFwd R
  let inC : (puncturedSquareFD ℤ).toDGA.A →+ (crossingFD ℤ).toDGA.A :=
    { toFun := fun c ↦ ⟨c, 0⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ SquareZeroExtCarrier.ext rfl (add_zero _).symm }
  let inK (i : CrossingKIdx) : (E (puncturedSquareFD ℤ).toDGA).A →+ (crossingFD ℤ).toDGA.A :=
    { toFun := fun u ↦ let _ := (crossingKMod ℤ).rmodule; ⟨0, op u • gen (crossingKData ℤ) i⟩
      map_zero' := SquareZeroExtCarrier.ext rfl (by
        dsimp only; let _ := (crossingKMod ℤ).rmodule; rw [MulOpposite.op_zero, zero_smul]; rfl)
      map_add' := fun u v ↦ SquareZeroExtCarrier.ext (add_zero _).symm (by
        dsimp only; let _ := (crossingKMod ℤ).rmodule
        change op (u + v) • gen (crossingKData ℤ) i = op u • gen (crossingKData ℤ) i + op v • gen (crossingKData ℤ) i
        rw [MulOpposite.op_add, add_smul]) }
  let invLin : (crossingFD R).toDGA.A →ₗ[R] (baseChangeDGA R (crossingFD ℤ).toDGA).A :=
    { toFun := fun x ↦
        liftBCAdd inC ((bcPSIso R).inv.toAlgebraHom x.fst) +
          ∑ i : CrossingKIdx, liftBCAdd (inK i)
            ((bcEnvDGA (bcPSIso R)).inv.toAlgebraHom (ent (crossingKData R) x.snd i))
      map_add' := fun x y ↦ by
        change liftBCAdd inC ((bcPSIso R).inv.toAlgebraHom (x.fst + y.fst)) +
            ∑ i : CrossingKIdx, liftBCAdd (inK i)
              ((bcEnvDGA (bcPSIso R)).inv.toAlgebraHom (ent (crossingKData R) x.snd i + ent (crossingKData R) y.snd i)) = _
        rw [map_add (bcPSIso R).inv.toAlgebraHom, map_add (liftBCAdd inC),
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_add (bcEnvDGA (bcPSIso R)).inv.toAlgebraHom, map_add (liftBCAdd (inK i))],
          Finset.sum_add_distrib]
        abel
      map_smul' := fun r x ↦ by
        change liftBCAdd inC ((bcPSIso R).inv.toAlgebraHom (r • x.fst)) +
            ∑ i : CrossingKIdx, liftBCAdd (inK i)
              ((bcEnvDGA (bcPSIso R)).inv.toAlgebraHom (r • ent (crossingKData R) x.snd i)) = _
        rw [map_smul (bcPSIso R).inv.toAlgebraHom, map_smul (liftBCAdd inC),
          Finset.sum_congr rfl fun i _ ↦ by
            rw [map_smul (bcEnvDGA (bcPSIso R)).inv.toAlgebraHom, map_smul (liftBCAdd (inK i))],
          ← Finset.smul_sum, ← smul_add]; rfl }
  have hfwd_tmul : ∀ (r : R) (a : (crossingFD ℤ).toDGA.A),
      fwd.toAlgebraHom (r ⊗ₜ[ℤ] (⟨a⟩ : AsRing (crossingFD ℤ).toDGA.A)) =
        r • bcCrossingSpecRing R a := fun r a ↦ by
    dsimp only [fwd]; unfold bcCrossingFwd; exact bcHomOfRingHom_tmul _ _ _ r a
  StrictDGAIso.ofHom fwd invLin
    (fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul r x =>
        obtain ⟨⟨c, m⟩⟩ := x

        rw [hfwd_tmul, map_smul]
        change r • (liftBCAdd inC ((bcPSIso R).inv.toAlgebraHom (bcSpec (bcPSIso R) c)) +
            ∑ i : CrossingKIdx, liftBCAdd (inK i)
              ((bcEnvDGA (bcPSIso R)).inv.toAlgebraHom (ent (crossingKData R) (bcSpecK R m) i))) = _
        rw [bcInv_spec (bcPSIso R) c, liftBCAdd_tmul,
          Finset.sum_congr rfl fun i _ ↦ by
            rw [bcSpecK_ent, bcInv_spec (bcEnvDGA (bcPSIso R)), liftBCAdd_tmul],
          ← TensorProduct.tmul_sum, ← TensorProduct.tmul_add]
        change r • ((1 : R) ⊗ₜ[ℤ] _) = _
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        congr 1; apply AsRing.ext
        have hsum : (⟨inC c⟩ + ∑ i : CrossingKIdx, (⟨inK i (ent (crossingKData ℤ) m i)⟩ :
              AsRing (crossingFD ℤ).toDGA.A)).val = ⟨c, m⟩ := by
          have hv : ∀ (s : Finset CrossingKIdx) (g : CrossingKIdx → AsRing (crossingFD ℤ).toDGA.A),
              (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := by
            intro s g; classical
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AsRing.val_add, ih]
          rw [AsRing.val_add, hv]
          let termZ (i : CrossingKIdx) : SquareZeroExtCarrier (puncturedSquareFD ℤ).toDGA (crossingKBim ℤ) :=
            ⟨0, (let _ := (crossingKMod ℤ).rmodule; op (ent (crossingKData ℤ) m i) • gen (crossingKData ℤ) i)⟩
          change (⟨c, 0⟩ + ∑ i : CrossingKIdx, termZ i) = ⟨c, m⟩
          apply SquareZeroExtCarrier.ext
          · rw [SquareZeroExtCarrier.add_fst]
            have hfst : ∀ s : Finset CrossingKIdx, (∑ i ∈ s, termZ i).fst = 0 := by
              intro s; classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih => rw [Finset.sum_insert ha, SquareZeroExtCarrier.add_fst, ih]; rfl
            rw [hfst, add_zero]
          · rw [SquareZeroExtCarrier.add_snd, zero_add]
            apply ent_ext; funext j
            have hsnd : ∀ s : Finset CrossingKIdx, (∑ i ∈ s, termZ i).snd =
                ∑ i ∈ s, (let _ := (crossingKMod ℤ).rmodule;
                  op (ent (crossingKData ℤ) m i) • gen (crossingKData ℤ) i) := by
              intro s; classical
              induction s using Finset.induction_on with
              | empty => rfl
              | insert a s ha ih =>
                rw [Finset.sum_insert ha, SquareZeroExtCarrier.add_snd, ih, Finset.sum_insert ha]
            rw [hsnd, ent_sum, Finset.sum_apply, Finset.sum_eq_single j]
            · rw [ent_smul, ent_gen, Pi.single_eq_same]; exact f_ent (crossingKData ℤ) m j
            · intro i _ hij; rw [ent_smul, ent_gen, Pi.single_eq_of_ne hij.symm, zero_mul]
            · intro h; exact absurd (Finset.mem_univ j) h
        exact hsum)
    (fun y ↦ by
      have hC : ∀ u : (baseChangeDGA R (puncturedSquareFD ℤ).toDGA).A,
          fwd.toAlgebraHom (liftBCAdd inC u) = ⟨(bcPSIso R).fwd.toAlgebraHom u, 0⟩ := by
        intro u
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, h₁, h₂]
          exact SquareZeroExtCarrier.ext rfl (add_zero _).symm
        | tmul r c =>
          obtain ⟨c⟩ := c
          rw [liftBCAdd_tmul, hfwd_tmul, bcFwd_tmul]
          apply SquareZeroExtCarrier.ext
          · rfl
          · change r • bcSpecK R 0 = 0; rw [map_zero, smul_zero]
      have hK : ∀ (i : CrossingKIdx) (u : (baseChangeDGA R (E (puncturedSquareFD ℤ).toDGA)).A),
          fwd.toAlgebraHom (liftBCAdd (inK i) u) =
            (let _ := (crossingKMod R).rmodule
             ⟨0, op ((bcEnvDGA (bcPSIso R)).fwd.toAlgebraHom u) • gen (crossingKData R) i⟩) := by
        intro i u
        induction u using TensorProduct.inductionOn with
        | add u₁ u₂ h₁ h₂ =>
          rw [map_add, map_add, map_add, h₁, h₂]
          apply SquareZeroExtCarrier.ext
          · exact (add_zero _).symm
          · dsimp only
            let _ := (crossingKMod R).rmodule
            change op ((bcEnvDGA (bcPSIso R)).fwd.toAlgebraHom u₁) • gen (crossingKData R) i +
                op ((bcEnvDGA (bcPSIso R)).fwd.toAlgebraHom u₂) • gen (crossingKData R) i =
              op ((bcEnvDGA (bcPSIso R)).fwd.toAlgebraHom u₁ + (bcEnvDGA (bcPSIso R)).fwd.toAlgebraHom u₂) •
                gen (crossingKData R) i
            rw [MulOpposite.op_add, add_smul]
        | tmul r v =>
          obtain ⟨v⟩ := v
          rw [liftBCAdd_tmul, hfwd_tmul, bcFwd_tmul]
          apply SquareZeroExtCarrier.ext
          · change r • sC 0 = 0; rw [map_zero, smul_zero]
          · let _ := (crossingKMod R).rmodule; let _ := (crossingKMod R).isScalarTower
            change r • bcSpecK R (let _ := (crossingKMod ℤ).rmodule; op v • gen (crossingKData ℤ) i) =
              op (r • sEC v) • gen (crossingKData R) i
            rw [MulOpposite.op_smul, smul_assoc]
            congr 1
            apply ent_ext; funext j
            rw [bcSpecK_ent, ent_smul, ent_smul, ent_gen, ent_gen]
            by_cases hji : j = i
            · subst hji; rw [Pi.single_eq_same, Pi.single_eq_same, map_mul,
                bcEnv_spec_crossingKData_f R j]
            · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, zero_mul, zero_mul, map_zero]
      let term (i : CrossingKIdx) : SquareZeroExtCarrier (puncturedSquareFD R).toDGA (crossingKBim R) :=
        ⟨0, (let _ := (crossingKMod R).rmodule; op (ent (crossingKData R) y.snd i) • gen (crossingKData R) i)⟩
      change fwd.toAlgebraHom (liftBCAdd inC ((bcPSIso R).inv.toAlgebraHom y.fst) +
          ∑ i : CrossingKIdx, liftBCAdd (inK i)
            ((bcEnvDGA (bcPSIso R)).inv.toAlgebraHom (ent (crossingKData R) y.snd i))) = y
      rw [map_add, map_sum, hC, (bcPSIso R).right_inv]
      have hsum_eq : ∑ i : CrossingKIdx, fwd.toAlgebraHom (liftBCAdd (inK i)
            ((bcEnvDGA (bcPSIso R)).inv.toAlgebraHom (ent (crossingKData R) y.snd i))) =
          ∑ i : CrossingKIdx, term i :=
        Finset.sum_congr rfl fun i _ ↦ (hK i _).trans (by rw [(bcEnvDGA (bcPSIso R)).right_inv])
      rw [hsum_eq]
      apply SquareZeroExtCarrier.ext
      · rw [SquareZeroExtCarrier.add_fst]
        have hfst : ∀ s : Finset CrossingKIdx, (∑ i ∈ s, term i).fst = 0 := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih => rw [Finset.sum_insert ha, SquareZeroExtCarrier.add_fst, ih]; rfl
        rw [hfst, add_zero]
      · rw [SquareZeroExtCarrier.add_snd, zero_add]
        apply ent_ext; funext j
        have hsnd : ∀ s : Finset CrossingKIdx, (∑ i ∈ s, term i).snd =
            ∑ i ∈ s, (let _ := (crossingKMod R).rmodule;
              op (ent (crossingKData R) y.snd i) • gen (crossingKData R) i) := by
          intro s; classical
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, SquareZeroExtCarrier.add_snd, ih, Finset.sum_insert ha]
        rw [hsnd, ent_sum, Finset.sum_apply, Finset.sum_eq_single j]
        · rw [ent_smul, ent_gen, Pi.single_eq_same]; exact f_ent (crossingKData R) y.snd j
        · intro i _ hij; rw [ent_smul, ent_gen, Pi.single_eq_of_ne hij.symm, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j) h)

lemma bcCrossingIso_spec_projAA (R : Type) [CommRing R] (x : (crossingFD ℤ).toDGA.A) :
    bcSpec (bcP1AAIso R) ((crossingProjAA ℤ).toAlgebraHom x) =
      (crossingProjAA R).toAlgebraHom (bcSpec (bcCrossingIso R) x) := by
  have h : bcSpec (bcCrossingIso R) x = bcCrossingSpecRing R x := by
    change (bcCrossingFwd R).toAlgebraHom ((1 : R) ⊗ₜ[ℤ] (⟨x⟩ : AsRing (crossingFD ℤ).toDGA.A)) =
      bcCrossingSpecRing R x
    dsimp only [bcCrossingFwd]; rw [bcHomOfRingHom_tmul, one_smul]
  change bcSpec (bcP1AAIso R) ((psProjAA ℤ).toAlgebraHom x.fst) =
    (psProjAA R).toAlgebraHom (bcSpec (bcCrossingIso R) x).fst
  rw [h]; exact bcPSIso_spec_psProjAA R x.fst

/-- Exported base-change DG algebra homomorphisms `baseChangeDGA R (crossingFD ℤ) ≃ crossingFD R`. -/
abbrev baseChangeCrossingHom (R : Type) [CommRing R] :
    (baseChangeDGA R (crossingFD ℤ).toDGA).Hom (crossingFD R).toDGA :=
  (bcCrossingIso R).fwd

/-- Exported inverse base-change DG algebra homomorphism `crossingFD R → baseChangeDGA R (crossingFD ℤ)`. -/
abbrev baseChangeCrossingInv (R : Type) [CommRing R] :
    (crossingFD R).toDGA.Hom (baseChangeDGA R (crossingFD ℤ).toDGA) :=
  (bcCrossingIso R).inv

end IntegralARC.Crossing
