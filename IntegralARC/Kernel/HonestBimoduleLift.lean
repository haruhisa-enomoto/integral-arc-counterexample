module

public import IntegralARC.Kernel.BimoduleFiltration
public import IntegralARC.Kernel.HonestLift
public import IntegralARC.Kernel.FiniteCarrier
public import IntegralARC.Lift.BimoduleTwoSidedLift
public import IntegralARC.Lift.Triangulated.LocalizeTransport

/-! # Honest compact lifts of bimodules

Let `A₁`, `B` be finite directed DG algebras over a principal ideal domain and let `L_i` be finite
cell `A₁`-modules. The left bimodule tests are `L_i ⊠ B`. For a DG `A₁ ⊗ B`-module `M`, filter by
the idempotents `1 ⊗ e_k`. The `k`-th corner is `N_k ⊠ S_k`, with `N_k` the corner restricted to
`A₁` and `S_k` the simple module. The functor `− ⊠ S_k` preserves compact objects, because `S_k`
is a finite cell up to quasi-isomorphism, and sends each `L_i` into the localizing closure of the
bimodule tests. So if the localization of every `N_k` at the `L_i` is that of a compact object, the
localization of `M` at the bimodule tests is that of a compact object
(`localCompactImage_bimodK1`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits DifferentialGradedModule IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra ObjectProperty

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {R : Type} [CommRing R]

theorem HasFiniteVertexCell.projective {A : FiniteDirectedDGA R}
    {P : DifferentialGradedModule.{0, 0, 0} A.toDGA} (hP : A.HasFiniteVertexCell P) :
    Module.Projective R P.M := by
  have := hP.free_finite.1
  infer_instance

section Cells

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- The simple module is a finite cell in the derived category. -/
theorem exists_cell_charModule (B : FiniteDirectedDGA R) (k : Fin B.numVertices) :
    ∃ C : DifferentialGradedModule.{0, 0, 0} B.toDGA, B.HasFiniteVertexCell C ∧
      Nonempty ((toDerivedCategory' B.toDGA).obj C ≅
        (toDerivedCategory' B.toDGA).obj (charModule (FiniteDirectedDGA'.vertexChar B k))) := by
  have : Module.Finite R (charModule (FiniteDirectedDGA'.vertexChar B k)).M :=
    inferInstanceAs (Module.Finite R R)
  exact B.exists_finiteVertexCell_iso_of_boundedFGCohomology _
    (hasBoundedFGCohomology_of_finite B _ (lo := 0) (hi := 0) (charModule_bounded _))

/-- **`− ⊠ S` preserves compact objects** when `S` is a finite cell up to quasi-isomorphism. -/
theorem isCompactObject_dgExtLeftFunctor_obj (A₁ B : FiniteDirectedDGA R)
    (S : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hS : ∃ C : DifferentialGradedModule.{0, 0, 0} B.toDGA, B.HasFiniteVertexCell C ∧
      Nonempty ((toDerivedCategory' B.toDGA).obj C ≅ (toDerivedCategory' B.toDGA).obj S))
    {X : derivedCategory' A₁.toDGA} (hX : IsCompactObject.{0} X) :
    IsCompactObject.{0} ((dgExtLeftFunctor A₁.toDGA S).obj X) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := A₁.exists_finiteVertexCell_of_compact X hX
  obtain ⟨C, hC, ⟨eC⟩⟩ := hS
  obtain ⟨lo, hi, hb⟩ := hP.bounded
  have := HasFiniteVertexCell.projective hP
  have e1 : (dgExtLeftFunctor A₁.toDGA S).obj X ≅
      (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj (dgExtModule P S) :=
    (dgExtLeftFunctor A₁.toDGA S).mapIso eP.symm ≪≫
      derivedTensor_dgExtLeftBimodule_iso (hP.leftOrthogonal_acyclic) S
  have e2 : (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj (dgExtModule P S) ≅
      (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj (dgExtModule P C) :=
    (nonempty_dgExtRightFunctor_obj_iso P lo hi hb S).some.symm ≪≫
      (dgExtRightFunctor P B.toDGA).mapIso eC.symm ≪≫
      derivedTensor_dgExtRightBimodule_iso P (hC.leftOrthogonal_acyclic)
  exact isCompactObject_of_iso (e1 ≪≫ e2)
    (hasFiniteVertexCell_dgExtModule A₁ B hP hC).isCompactObject

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- **`− ⊠ S` sends a cell `L` into the localizing closure of `L ⊠ B`.** -/
theorem dgExtLeftFunctor_obj_mem (A₁ B : FiniteDirectedDGA R)
    {L : DifferentialGradedModule.{0, 0, 0} A₁.toDGA} (hL : A₁.HasFiniteVertexCell L)
    (S : DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    (ofObj (fun _ : PUnit.{1} ↦ (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj
      (dgExtModule L (regularModule B.toDGA)))).localizingClosure.{0}
      ((dgExtLeftFunctor A₁.toDGA S).obj ((toDerivedCategory' A₁.toDGA).obj L)) := by
  obtain ⟨lo, hi, hb⟩ := hL.bounded
  have := HasFiniteVertexCell.projective hL
  let T := (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj
    (dgExtModule L (regularModule B.toDGA))
  let G := dgExtRightFunctor L B.toDGA
  let gen := (toDerivedCategory' B.toDGA).obj (regularModule B.toDGA)
  have : IsCompactObject.{0} gen := (hasFiniteVertexCell_regularModule B).isCompactObject
  have : ∀ J : Type, PreservesColimitsOfShape (Discrete J) G := fun J ↦
    (DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedHomFunctor
      (dgExtRightBimodule L B.toDGA)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hG : (ObjectProperty.singleton gen).IsWeakTriangulatedGenerator :=
    isWeakTriangulatedGenerator_q_regularModule B.toDGA
  have hall := WindowLift.localizingClosure_of_weakGenerator hG ((toDerivedCategory' B.toDGA).obj S)
  have eT : G.obj gen ≅ T :=
    derivedTensor_dgExtRightBimodule_iso L (B.regularModule_leftOrthogonal_acyclic)
  have hle := WindowLift.localizingClosure_le_inverseImage G (ofObj fun _ : PUnit.{1} ↦ gen)
    (ofObj fun _ : PUnit.{1} ↦ T) (fun X hX ↦ by
      obtain ⟨⟨⟩⟩ := hX
      exact (ofObj fun _ : PUnit.{1} ↦ T).localizingClosure.prop_of_iso eT.symm
        ((ofObj fun _ : PUnit.{1} ↦ T).le_localizingClosure _ (ofObj_apply _ PUnit.unit)))
  have hGS := hle _ hall
  have e : (dgExtLeftFunctor A₁.toDGA S).obj ((toDerivedCategory' A₁.toDGA).obj L) ≅
      G.obj ((toDerivedCategory' B.toDGA).obj S) :=
    derivedTensor_dgExtLeftBimodule_iso (hL.leftOrthogonal_acyclic) S ≪≫
      (nonempty_dgExtRightFunctor_obj_iso L lo hi hb S).some.symm
  exact (ofObj fun _ : PUnit.{1} ↦ T).localizingClosure.prop_of_iso e.symm hGS

/-- **Honest compact lift on the left.** If the localization of each restricted vertex corner
`N_k` at the cells `L_i` is that of a compact object, then the localization of `M` at the
bimodule tests `L_i ⊠ B` is that of a compact object. -/
theorem localCompactImage_bimodK1 (A₁ B : FiniteDirectedDGA R) {ι : Type}
    (L : ι → DifferentialGradedModule.{0, 0, 0} A₁.toDGA) (hL : ∀ i, A₁.HasFiniteVertexCell (L i))
    (M : DifferentialGradedModule.{0, 0, 0} (A₁.tensorFD B).toDGA)
    (h : ∀ k : Fin B.numVertices,
      letI : ∀ i, IsCompactObject.{0} ((toDerivedCategory' A₁.toDGA).obj (L i)) :=
        fun i ↦ (hL i).isCompactObject
      WindowLift.localCompactImage (fun i ↦ (toDerivedCategory' A₁.toDGA).obj (L i))
        ((toDerivedCategory' A₁.toDGA).obj (restrictScalars (tensorInclLeft A₁.toDGA B.toDGA)
          ((((FiniteDirectedDGA'.directedIdems B).tensorRight A₁.toDGA).vertexIdem k).corner M)))) :
    letI := bimodK1_isCompact A₁ B L hL
    WindowLift.localCompactImage (bimodK1 A₁ B L)
      ((toDerivedCategory' (A₁.tensorFD B).toDGA).obj M) := by
  have : ∀ i, IsCompactObject.{0} ((toDerivedCategory' A₁.toDGA).obj (L i)) :=
    fun i ↦ (hL i).isCompactObject
  let K1 : ι → derivedCategory' (tensorProduct A₁.toDGA B.toDGA) := bimodK1 A₁ B L
  have hK1 : ∀ i, IsCompactObject.{0} (K1 i) := bimodK1_isCompact A₁ B L hL
  refine @localCompactImage_of_vertexCorners R _ (tensorProduct A₁.toDGA B.toDGA) _
    ((FiniteDirectedDGA'.directedIdems B).tensorRight A₁.toDGA) ι K1 hK1 M (fun k ↦ ?_)
  let χ := FiniteDirectedDGA'.vertexChar B k
  let C := (((FiniteDirectedDGA'.directedIdems B).tensorRight A₁.toDGA).vertexIdem k).corner M
  let N := restrictScalars (tensorInclLeft A₁.toDGA B.toDGA) C
  let F := dgExtLeftFunctor A₁.toDGA (charModule χ)
  have : ∀ J : Type, PreservesColimitsOfShape (Discrete J) F := fun J ↦
    (DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedHomFunctor
      (dgExtLeftBimodule A₁.toDGA (charModule χ))).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have e1 : UpperIdem.dQ C ≅
      (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj (dgExtModule N (charModule χ)) :=
    (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).mapIso
      (scalarRightIso (actsRightBy_vertexCorner A₁.toDGA B M k)).symm
  have e2 := (nonempty_dgExtLeftFunctor_obj_iso N (charModule χ) 0 0 (charModule_bounded χ)).some
  refine WindowLift.localCompactImage_of_iso (e2 ≪≫ e1.symm) ?_
  obtain ⟨X, hX, ⟨eX⟩⟩ := h k
  refine ⟨F.obj X, isCompactObject_dgExtLeftFunctor_obj A₁ B _ (exists_cell_charModule B k) hX, ?_⟩
  refine WindowLift.nonempty_localize_functor_iso K1
    (fun i ↦ (toDerivedCategory' A₁.toDGA).obj (L i)) F (fun i ↦ ?_) eX
  refine localizingClosure_le ?_ _ (dgExtLeftFunctor_obj_mem A₁ B (hL i) (charModule χ))
  rintro _ ⟨⟨⟩⟩
  exact (ofObj K1).le_localizingClosure _ (ofObj_apply _ i)

/-- **`S ⊠ −` preserves compact objects** when `S` is a finite cell up to quasi-isomorphism. -/
theorem isCompactObject_dgExtRightFunctor_obj (A₁ B : FiniteDirectedDGA R)
    (S : DifferentialGradedModule.{0, 0, 0} A₁.toDGA)
    (hS : ∃ C : DifferentialGradedModule.{0, 0, 0} A₁.toDGA, A₁.HasFiniteVertexCell C ∧
      Nonempty ((toDerivedCategory' A₁.toDGA).obj C ≅ (toDerivedCategory' A₁.toDGA).obj S))
    {X : derivedCategory' B.toDGA} (hX : IsCompactObject.{0} X) :
    IsCompactObject.{0} ((dgExtRightFunctor S B.toDGA).obj X) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := B.exists_finiteVertexCell_of_compact X hX
  obtain ⟨C, hC, ⟨eC⟩⟩ := hS
  obtain ⟨lo, hi, hb⟩ := hP.bounded
  have := HasFiniteVertexCell.projective hP
  have e1 : (dgExtRightFunctor S B.toDGA).obj X ≅
      (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj (dgExtModule S P) :=
    (dgExtRightFunctor S B.toDGA).mapIso eP.symm ≪≫
      derivedTensor_dgExtRightBimodule_iso S (hP.leftOrthogonal_acyclic)
  have e2 : (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj (dgExtModule S P) ≅
      (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj (dgExtModule C P) :=
    (nonempty_dgExtLeftFunctor_obj_iso S P lo hi hb).some.symm ≪≫
      (dgExtLeftFunctor A₁.toDGA P).mapIso eC.symm ≪≫
      derivedTensor_dgExtLeftBimodule_iso (hC.leftOrthogonal_acyclic) P
  exact isCompactObject_of_iso (e1 ≪≫ e2)
    (hasFiniteVertexCell_dgExtModule A₁ B hC hP).isCompactObject

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- **`S ⊠ −` sends a cell `L` into the localizing closure of `A₁ ⊠ L`.** -/
theorem dgExtRightFunctor_obj_mem (A₁ B : FiniteDirectedDGA R)
    {L : DifferentialGradedModule.{0, 0, 0} B.toDGA} (hL : B.HasFiniteVertexCell L)
    (S : DifferentialGradedModule.{0, 0, 0} A₁.toDGA) :
    (ofObj (fun _ : PUnit.{1} ↦ (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj
      (dgExtModule (regularModule A₁.toDGA) L))).localizingClosure.{0}
      ((dgExtRightFunctor S B.toDGA).obj ((toDerivedCategory' B.toDGA).obj L)) := by
  obtain ⟨lo, hi, hb⟩ := hL.bounded
  have := HasFiniteVertexCell.projective hL
  let T := (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj
    (dgExtModule (regularModule A₁.toDGA) L)
  let G := dgExtLeftFunctor A₁.toDGA L
  let gen := (toDerivedCategory' A₁.toDGA).obj (regularModule A₁.toDGA)
  have : IsCompactObject.{0} gen := (hasFiniteVertexCell_regularModule A₁).isCompactObject
  have : ∀ J : Type, PreservesColimitsOfShape (Discrete J) G := fun J ↦
    (DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedHomFunctor
      (dgExtLeftBimodule A₁.toDGA L)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hG : (ObjectProperty.singleton gen).IsWeakTriangulatedGenerator :=
    isWeakTriangulatedGenerator_q_regularModule A₁.toDGA
  have hall := WindowLift.localizingClosure_of_weakGenerator hG ((toDerivedCategory' A₁.toDGA).obj S)
  have eT : G.obj gen ≅ T :=
    derivedTensor_dgExtLeftBimodule_iso (A₁.regularModule_leftOrthogonal_acyclic) L
  have hle := WindowLift.localizingClosure_le_inverseImage G (ofObj fun _ : PUnit.{1} ↦ gen)
    (ofObj fun _ : PUnit.{1} ↦ T) (fun X hX ↦ by
      obtain ⟨⟨⟩⟩ := hX
      exact (ofObj fun _ : PUnit.{1} ↦ T).localizingClosure.prop_of_iso eT.symm
        ((ofObj fun _ : PUnit.{1} ↦ T).le_localizingClosure _ (ofObj_apply _ PUnit.unit)))
  have hGS := hle _ hall
  have e : (dgExtRightFunctor S B.toDGA).obj ((toDerivedCategory' B.toDGA).obj L) ≅
      G.obj ((toDerivedCategory' A₁.toDGA).obj S) :=
    derivedTensor_dgExtRightBimodule_iso S (hL.leftOrthogonal_acyclic) ≪≫
      (nonempty_dgExtLeftFunctor_obj_iso S L lo hi hb).some.symm
  exact (ofObj fun _ : PUnit.{1} ↦ T).localizingClosure.prop_of_iso e.symm hGS

/-- **Honest compact lift on the right.** If the localization of each restricted vertex corner
for the idempotents `e_k ⊗ 1` at the cells `R_j` is that of a compact object, then the
localization of `M` at the bimodule tests `A₁ ⊠ R_j` is that of a compact object. -/
theorem localCompactImage_bimodK2 (A₁ B : FiniteDirectedDGA R) {ι : Type}
    (L : ι → DifferentialGradedModule.{0, 0, 0} B.toDGA) (hL : ∀ i, B.HasFiniteVertexCell (L i))
    (M : DifferentialGradedModule.{0, 0, 0} (A₁.tensorFD B).toDGA)
    (h : ∀ k : Fin A₁.numVertices,
      letI : ∀ i, IsCompactObject.{0} ((toDerivedCategory' B.toDGA).obj (L i)) :=
        fun i ↦ (hL i).isCompactObject
      WindowLift.localCompactImage (fun i ↦ (toDerivedCategory' B.toDGA).obj (L i))
        ((toDerivedCategory' B.toDGA).obj (restrictScalars (tensorInclRight A₁.toDGA B.toDGA)
          ((((FiniteDirectedDGA'.directedIdems A₁).tensorLeft B.toDGA).vertexIdem k).corner M)))) :
    letI := bimodK2_isCompact A₁ B L hL
    WindowLift.localCompactImage (bimodK2 A₁ B L)
      ((toDerivedCategory' (A₁.tensorFD B).toDGA).obj M) := by
  have : ∀ i, IsCompactObject.{0} ((toDerivedCategory' B.toDGA).obj (L i)) :=
    fun i ↦ (hL i).isCompactObject
  let K2 : ι → derivedCategory' (tensorProduct A₁.toDGA B.toDGA) := bimodK2 A₁ B L
  have hK2 : ∀ i, IsCompactObject.{0} (K2 i) := bimodK2_isCompact A₁ B L hL
  refine @localCompactImage_of_vertexCorners R _ (tensorProduct A₁.toDGA B.toDGA) _
    ((FiniteDirectedDGA'.directedIdems A₁).tensorLeft B.toDGA) ι K2 hK2 M (fun k ↦ ?_)
  let χ := FiniteDirectedDGA'.vertexChar A₁ k
  let C := (((FiniteDirectedDGA'.directedIdems A₁).tensorLeft B.toDGA).vertexIdem k).corner M
  let N := restrictScalars (tensorInclRight A₁.toDGA B.toDGA) C
  let F := dgExtRightFunctor (charModule χ) B.toDGA
  have : ∀ J : Type, PreservesColimitsOfShape (Discrete J) F := fun J ↦
    (DifferentialGraded.Bimodule.derivedTensorFunctor_adj_derivedHomFunctor
      (dgExtRightBimodule (charModule χ) B.toDGA)).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have e1 : UpperIdem.dQ C ≅
      (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).obj (dgExtModule (charModule χ) N) :=
    (toDerivedCategory' (tensorProduct A₁.toDGA B.toDGA)).mapIso
      (scalarLeftIso (actsLeftBy_vertexCorner A₁ B.toDGA M k)).symm
  have e2 := (nonempty_dgExtRightFunctor_obj_iso (charModule χ) 0 0 (charModule_bounded χ) N).some
  refine WindowLift.localCompactImage_of_iso (e2 ≪≫ e1.symm) ?_
  obtain ⟨X, hX, ⟨eX⟩⟩ := h k
  refine ⟨F.obj X, isCompactObject_dgExtRightFunctor_obj A₁ B _
    (exists_cell_charModule A₁ k) hX, ?_⟩
  refine WindowLift.nonempty_localize_functor_iso K2
    (fun i ↦ (toDerivedCategory' B.toDGA).obj (L i)) F (fun i ↦ ?_) eX
  refine localizingClosure_le ?_ _ (dgExtRightFunctor_obj_mem A₁ B (hL i) (charModule χ))
  rintro _ ⟨⟨⟩⟩
  exact (ofObj K2).le_localizingClosure _ (ofObj_apply _ i)

end Cells

end IntegralARC.Kernel
