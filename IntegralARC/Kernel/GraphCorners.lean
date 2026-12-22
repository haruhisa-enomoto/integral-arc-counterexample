module

public import IntegralARC.Kernel.ChartCorner
public import IntegralARC.Kernel.GraphCharts

/-! # The two families of vertex corners of a graph -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.ColRep

open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  DifferentialGradedAlgebra IntegralARC.Lift MulOpposite

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [CommRing k] {A B : FiniteDirectedDGA k}
  {R : DifferentialGradedAlgebra.{0,0} k} {P Q : Type}
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (I : ColRep A.toDGA R P) (F : ColRep B.toDGA R Q)

def AtVertices (B : FiniteDirectedDGA k) (F : ColRep B.toDGA R Q) (v : Q → Fin B.numVertices) :
    Prop := ∀ i, F.val (B.idem i) = Matrix.diagonal fun q ↦ if v q = i then F.ε q else 0

abbrev rowIdem (A B : FiniteDirectedDGA k) (i : Fin A.numVertices) :=
  ((FiniteDirectedDGA'.directedIdems A.oppFD).tensorLeft B.toDGA).vertexIdem i.rev

abbrev colIdem (A B : FiniteDirectedDGA k) (j : Fin B.numVertices) :=
  ((FiniteDirectedDGA'.directedIdems B).tensorRight A.oppFD.toDGA).vertexIdem j

abbrev rightCorner (i : Fin A.numVertices) :=
  restrictScalars (tensorInclRight A.oppFD.toDGA B.toDGA)
    ((rowIdem A B i).corner (gTensor I F))

abbrev leftCorner (j : Fin B.numVertices) :=
  restrictScalars (tensorInclLeft A.oppFD.toDGA B.toDGA)
    ((colIdem A B j).corner (gTensor I F))

theorem right_mask {u : P → Fin A.numVertices} (hu : AtVertices A I u)
    (i : Fin A.numVertices) (x : (gTensor I F).M) (p : P) :
    (rightChart I F).m ((rowIdem A B i).p (gTensor I F) x) p =
      if u p = i then (rightChart I F).m x p else 0 := by
  have he : (rowIdem A B i).f =
      (tensorInclLeft A.oppFD.toDGA B.toDGA).toAlgebraHom (rev A.toDGA (A.idem i)) := by
    rw [rowIdem, DirectedIdems.vertexIdem_f]
    change (tensorInclLeft A.oppFD.toDGA B.toDGA).toAlgebraHom
      (rev A.toDGA (A.idem i.rev.rev)) = _
    rw [Fin.rev_rev]
  rw [CornerIdem.p_apply, he]
  funext q
  change mat I F (tensorActionApply A.toDGA B.toDGA (graph I F)
    (GradedTensorProduct.includeLeft (oppAlgebra A.toDGA).grading B.toDGA.grading (rev A.toDGA (A.idem i))) x) p q = _
  rw [mat_inclL_zero I F _ (A.idem_deg0 i), hu, Matrix.diagonal_mul]
  split
  · exact (mat_cut I F x).1 p q
  · exact zero_mul _

theorem left_mask {v : Q → Fin B.numVertices} (hv : AtVertices B F v)
    (j : Fin B.numVertices) (x : (gTensor I F).M) (q : Q) :
    (leftChart I F).m ((colIdem A B j).p (gTensor I F) x) q =
      if v q = j then (leftChart I F).m x q else 0 := by
  rw [CornerIdem.p_apply, colIdem, DirectedIdems.vertexIdem_f]
  funext p
  change rev R (mat I F (tensorActionApply A.toDGA B.toDGA (graph I F)
    (GradedTensorProduct.includeRight (oppAlgebra A.toDGA).grading B.toDGA.grading (B.idem j)) x) p q) = _
  rw [mat_inclR, hv, Matrix.mul_diagonal]
  split
  · exact congrArg (rev R) ((mat_cut I F x).2 p q)
  · exact (congrArg (rev R) (mul_zero _)).trans (map_zero _)

def rightCornerChart {u : P → Fin A.numVertices} (hu : AtVertices A I u)
    (i : Fin A.numVertices) :
    Chart (matrixSpec B.toDGA R F.ε F.val) (rightCorner I F i)
      (fun p : {p // u p = i} ↦ I.ε p.val) :=
  Chart.corner _ _ _ (rightChart I F) (fun p ↦ u p = i) (right_mask I F hu i)

def leftCornerChart {v : Q → Fin B.numVertices} (hv : AtVertices B F v)
    (j : Fin B.numVertices) :
    Chart (matrixSpec A.oppFD.toDGA (oppAlgebra R) (rev R ∘ I.ε)
      (reverseMap A.toDGA R I.val)) (leftCorner I F j)
      (fun q : {q // v q = j} ↦ rev R (F.ε q.val)) :=
  Chart.corner _ _ _ (leftChart I F) (fun q ↦ v q = j) (left_mask I F hv j)

end IntegralARC.Kernel.ColRep
