module

public import IntegralARC.Kernel.PathMatrix

/-! # Honest compact lifts of blocks cut out by vertex idempotents -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
  DifferentialGradedAlgebra WindowLift Lift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

section

variable {D D' : Type*} [Category* D] [Category* D'] {X Y X₀ Y₀ : D}

def imageIso (F : D ⥤ D') (u : X ⟶ Y) [IsIso (F.map u)]
    (i : X₀ ⟶ X) (p : X ⟶ X₀) (j : Y₀ ⟶ Y) (q : Y ⟶ Y₀)
    (hip : i ≫ p = 𝟙 _) (hjq : j ≫ q = 𝟙 _) (hc : p ≫ i ≫ u = u ≫ q ≫ j) :
    F.obj X₀ ≅ F.obj Y₀ where
  hom := F.map i ≫ F.map u ≫ F.map q
  inv := F.map j ≫ inv (F.map u) ≫ F.map p
  hom_inv_id := by
    have h := congrArg F.map hc
    simp only [Functor.map_comp] at h
    simp only [Category.assoc]
    have r := congrArg F.map hip
    rw [F.map_comp, F.map_id] at r
    rw [← reassoc_of% h, IsIso.hom_inv_id_assoc, r, Category.comp_id, r]
  inv_hom_id := by
    have h := congrArg F.map hc
    simp only [Functor.map_comp] at h
    simp only [Category.assoc]
    have r := congrArg F.map hjq
    rw [F.map_comp, F.map_id] at r
    rw [reassoc_of% h, IsIso.inv_hom_id_assoc, r, Category.comp_id, r]

end

namespace Chart

variable {k : Type} [CommRing k] {A : FiniteDirectedDGA k}
  {W : Type} [AddCommGroup W] [Module k W] {L : Type} {S : RowSpec A.toDGA W L}
  {J : Type} {l : J → L} {X Y : DifferentialGradedModule.{0,0,0} A.toDGA}
  (C : Chart S X l) (P : J → Prop) [DecidablePred P]
  (D : Chart S Y (fun j : Subtype P ↦ l j.val))

def forgetOutside (j : J) : Option (Subtype P) := if h : P j then some ⟨j,h⟩ else none

theorem forgetOutside_val (j : J) (i : Subtype P) (h : forgetOutside P j = some i) :
    j = i.val := by
  unfold forgetOutside at h
  split at h
  · exact congrArg Subtype.val (Option.some.inj h)
  · contradiction

include C D in
theorem lift_vertex {ι : Type} (K : ι → derivedCategory' A.toDGA)
    [∀ i, IsCompactObject.{0} (K i)] (u : regularModule A.toDGA ⟶ X)
    (hu : IsIso ((localize K).map ((toDerivedCategory' A.toDGA).map u)))
    (i : Fin A.numVertices) (hc : ∀ a : A.toDGA.A, ∀ j,
      C.m (u.toFun (A.idem i * a)) j = if P j then C.m (u.toFun a) j else 0) :
    Lifts K Y := by
  let j := D.embed C (forgetOutside P) (fun p q h ↦ congrArg l (forgetOutside_val P p q h))
  let q := D.proj C Subtype.val (fun _ ↦ rfl)
  let G := toDerivedCategory' A.toDGA ⋙ localize K
  have : IsIso (G.map u) := hu
  refine ⟨(toDerivedCategory' A.toDGA).obj (A.vertexProj i),
    (FiniteDirectedDGA.HasFiniteVertexCell.vertexProj i).isCompactObject,
    ⟨imageIso G u (A.vertexProjIncl i) (A.vertexProjProj i) j q (A.vertexProjIncl_comp_proj i)
      ?_ ?_⟩⟩
  · apply D.ext_hom
    intro y
    change D.m (q.toFun (j.toFun y)) = D.m y
    funext t
    dsimp only [q, j]
    rw [m_proj, m_embed, forgetOutside, dite_eq_left t.property]
    rfl
  · apply C.ext_hom
    intro a
    change C.m (u.toFun (A.idem i * a)) = C.m (j.toFun (q.toFun (u.toFun a)))
    funext t
    dsimp only [q, j]
    rw [hc, m_embed, forgetOutside]
    by_cases ht : P t
    · rw [ite_eq_left ht, dite_eq_left ht]
      exact (D.m_proj C Subtype.val (fun _ ↦ rfl) (u.toFun a) ⟨t,ht⟩).symm
    · rw [ite_eq_right ht, dite_eq_right ht]
      rfl

end Chart

namespace PathMatrix

variable {k : Type} [CommRing k] {A : FiniteDirectedDGA k} {B R : DifferentialGradedAlgebra.{0,0} k}
  {P : Type} [Fintype P] [DecidableEq P] {ε : P → R.A}
  (D : PathMatrix B R ε) (φ : A.toDGA.Hom B)
  {X Y : DifferentialGradedModule.{0,0,0} A.toDGA}

theorem lift {ι : Type} (K : ι → derivedCategory' A.toDGA) [∀ i, IsCompactObject.{0} (K i)]
    (hl : PathLocal K φ) (h : MatrixQI B R ε D.f)
    (C : Chart (D.spec φ) X ε) (J : P → Prop) [DecidablePred J]
    (E : Chart (D.spec φ) Y (fun j : Subtype J ↦ ε j.val))
    (i : Fin A.numVertices)
    (hi : D.f (φ.toAlgebraHom (A.idem i)) = Matrix.diagonal fun p ↦ if J p then ε p else 0) :
    Lifts K Y := by
  refine C.lift_vertex J E K (D.unit φ C) (D.local_unit φ C K hl h) i ?_
  intro a p
  rw [D.unit_apply, D.unit_apply, map_mul, D.mul, hi]
  funext q
  rw [Matrix.diagonal_mul]
  split
  · exact (D.cut _).1 p q
  · exact zero_mul _

end PathMatrix
end IntegralARC.Kernel
