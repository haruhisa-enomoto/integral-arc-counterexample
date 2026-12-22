/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccBaseHom
public import IntegralARC.Kernel.TableBuild

/-! # Degrees, cuts and differentials of the letters

Uniform statements, used by `Meta/Table.lean`, for the images of labels under a DG homomorphism and
for matrix entries. The families of the predecessor are in `PredLetterSpecs.lean`. -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel IntegralARC.Kernel.TwistCol
open scoped BigOperators

section Labels

variable {R : Type} [CommRing R] {withPin : Bool} {B : DifferentialGradedAlgebra.{0, 0} R}
  (f : (p1Alg R withPin).Hom B)

lemma letterLab_left (l : P1Label) (hl : l.isPin = false) :
    f.toAlgebraHom (eP1 R l.tgt) * f.toAlgebraHom (pA R l hl) = f.toAlgebraHom (pA R l hl) :=
  (map_mul _ _ _).symm.trans (congrArg _ (HasSpec.ofLabel R l hl).left)

lemma letterLab_right (l : P1Label) (hl : l.isPin = false) :
    f.toAlgebraHom (pA R l hl) * f.toAlgebraHom (eP1 R l.src) = f.toAlgebraHom (pA R l hl) :=
  (map_mul _ _ _).symm.trans (congrArg _ (HasSpec.ofLabel R l hl).right)

lemma letterLab_mem (l : P1Label) (hl : l.isPin = false) :
    f.toAlgebraHom (pA R l hl) ∈ B.grading l.deg :=
  f.map_grading _ _ (HasSpec.ofLabel R l hl).deg

lemma letterLab_d (l : P1Label) (hl : l.isPin = false) :
    B.d (f.toAlgebraHom (pA R l hl)) = f.toAlgebraHom (p1LabelBoundary R l) :=
  (f.map_d _).symm.trans (congrArg _ (dP1_pA R l hl))

lemma letterIdem_mul (v : Fin 8) :
    f.toAlgebraHom (eP1 R v) * f.toAlgebraHom (eP1 R v) = f.toAlgebraHom (eP1 R v) :=
  (map_mul _ _ _).symm.trans (congrArg _ (eP1_idem R v))

lemma letterIdem_mem (v : Fin 8) : f.toAlgebraHom (eP1 R v) ∈ B.grading 0 :=
  f.map_grading _ _ (eP1_mem R v)

lemma letterIdem_d (v : Fin 8) : B.d (f.toAlgebraHom (eP1 R v)) = 0 :=
  (f.map_d _).symm.trans ((congrArg f.toAlgebraHom (eP1_d R v)).trans (map_zero _))

variable (g : (p1Alg R true).Hom B)

lemma letterEta_left : g.toAlgebraHom (eP1 R 4) * g.toAlgebraHom (aEta R) = g.toAlgebraHom (aEta R) :=
  (map_mul _ _ _).symm.trans (congrArg _ (hs_aEta R).left)

lemma letterEta_right : g.toAlgebraHom (aEta R) * g.toAlgebraHom (eP1 R 5) = g.toAlgebraHom (aEta R) :=
  (map_mul _ _ _).symm.trans (congrArg _ (hs_aEta R).right)

lemma letterEta_mem : g.toAlgebraHom (aEta R) ∈ B.grading (-1) := g.map_grading _ _ (hs_aEta R).deg

lemma letterEta_d : B.d (g.toAlgebraHom (aEta R)) = g.toAlgebraHom (ag R - at_ R) :=
  (g.map_d _).symm.trans (congrArg _ (dP1_aEta R))

end Labels

section Entries

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0, 0} k} {ι : Type} [Fintype ι]
  [DecidableEq ι] {T : Data A ι}

lemma letterEnt_mem {m : ℤ} {M : TwistEnd.Mat T} (h : M ∈ TwistEnd.gr T m) (j i : ι) :
    TwistEnd.val T M j i ∈ A.grading (m + T.deg i - T.deg j) := h j i

lemma letterEnt_left (M : TwistEnd.Mat T) (j i : ι) : T.f j * TwistEnd.val T M j i = TwistEnd.val T M j i :=
  (M.cut j i).1

lemma letterEnt_right (M : TwistEnd.Mat T) (j i : ι) : TwistEnd.val T M j i * T.f i = TwistEnd.val T M j i :=
  (M.cut j i).2

lemma letterEnt_d {m : ℤ} {M X : TwistEnd.Mat T} (h : M ∈ TwistEnd.gr T m) (hd : TwistEnd.dLin T M = X)
    (j l : ι) : (∑ i, T.δ j i * TwistEnd.val T M i l) +
        ((T.deg j).negOnePow : ℤ) • A.d (TwistEnd.val T M j l) -
      (m.negOnePow : ℤ) • ∑ i, TwistEnd.val T M j i * T.δ i l = TwistEnd.val T X j l :=
  (TwistEnd.val_dLin_homog T h j l).symm.trans (congrArg (fun Y ↦ TwistEnd.val T Y j l) hd)

end Entries

end IntegralARC.ProjectiveLine
