/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.SuccGammaInf

/-! # Specifications of the letters of `γ` of the successor and of its normalization -/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift IntegralARC.Kernel

variable {R : Type} [CommRing R] {withPin : Bool} {D : SuccNuRel3Data R withPin}

lemma SuccGammaData.g1_spec (G : SuccGammaData R withPin D) (k : Fin 3) : ULocSpec R 2 4 (-1) (G.g1 k) :=
  ⟨(G.g1_cut k).1, (G.g1_cut k).2, G.g1_mem k⟩

lemma SuccGammaData.g0_spec (G : SuccGammaData R withPin D) (k : Fin 4) (a : Fin 3) :
    ULocSpec R (rm1Base0 a) 4 (-2 - rm1Deg0 a) (G.g0 k a) :=
  ⟨(G.g0_cut k a).1, (G.g0_cut k a).2, G.g0_mem k a⟩

variable {G : SuccGammaData R withPin D}

lemma SuccGammaNorm.c1_spec (N : SuccGammaNorm R D G) (k : Fin 2) : ULocSpec R 0 4 (-2) (N.c1 k) :=
  ⟨(N.c1_cut k).1, (N.c1_cut k).2, N.c1_mem k⟩

lemma SuccGammaNorm.c0_spec (N : SuccGammaNorm R D G) (k p : Fin 3) :
    ULocSpec R (p0Base p) 4 (-3 - p0Deg p) (N.c0 k p) :=
  ⟨(N.c0_cut k p).1, (N.c0_cut k p).2, N.c0_mem k p⟩

end IntegralARC.ProjectiveLine
