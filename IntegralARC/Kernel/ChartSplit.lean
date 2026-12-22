module

public import IntegralARC.Kernel.RowChart

/-! # Adding or cancelling a block of rows -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.Chart

open CategoryTheory DifferentialGradedModule MulOpposite WindowLift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0,0} k}
  {W : Type} [AddCommGroup W] [Module k W] {L : Type} {S : RowSpec A W L}
  {X Y Z : DifferentialGradedModule.{0,0,0} A}
  {J K : Type} {l : J → L} {r : K → L}
  (C : Chart S X l) (D : Chart S Y r) (E : Chart S Z (Sum.elim l r))

def proj (inl : J → K) (h : ∀ j, r (inl j) = l j) : Y ⟶ X :=
  C.hom
    { toFun := fun x j ↦ D.m x (inl j)
      map_add' := fun _ _ ↦ by rw [map_add]; rfl
      map_smul' := fun _ _ ↦ by rw [map_smul]; rfl }
    (fun x j ↦ h j ▸ D.supp x (inl j))
    (fun n x hx j ↦ (D.deg n x).mp hx (inl j))
    (fun x j ↦ D.diff x (inl j))
    (fun x a j ↦ D.mul x a (inl j))

theorem m_proj (inl : J → K) (h : ∀ j, r (inl j) = l j) (x : Y.M) (j : J) :
    C.m ((C.proj D inl h).toFun x) j = D.m x (inl j) :=
  congrFun (C.m_hom _ _ _ _ _ x) j

def embed (p : K → Option J) (h : ∀ i j, p i = some j → r i = l j) : X ⟶ Y :=
  D.hom
    { toFun := fun x i ↦ ((p i).map (C.m x)).getD 0
      map_add' := fun x y ↦ by
        funext i
        rw [map_add]
        cases e : p i <;> simp [e]
      map_smul' := fun c x ↦ by
        funext i
        rw [map_smul]
        cases e : p i <;> simp [e] }
    (by
      intro x i
      change S.supp (r i) (((p i).map (C.m x)).getD 0)
      rcases e : p i with _ | j
      · exact S.supp_zero _
      · rw [h i j e]; exact C.supp _ _)
    (by
      intro n x hx i
      change S.degree _ (((p i).map (C.m x)).getD 0)
      cases p i with
      | none => exact D.degree_zero n i
      | some j => exact (C.deg n x).mp hx j)
    (by
      intro x i
      change ((p i).map (C.m (X.d x))).getD 0 = S.d (((p i).map (C.m x)).getD 0)
      cases p i with
      | none => exact S.d_zero.symm
      | some j => exact C.diff _ _)
    (by
      intro x a i
      change ((p i).map (C.m (op a • x))).getD 0 = S.act a (((p i).map (C.m x)).getD 0)
      cases p i with
      | none => exact (S.act_zero _).symm
      | some j => exact C.mul _ _ _)

theorem m_embed (p : K → Option J) (h : ∀ i j, p i = some j → r i = l j) (x : X.M) (i : K) :
    D.m ((C.embed D p h).toFun x) i = ((p i).map (C.m x)).getD 0 :=
  congrFun (D.m_hom _ _ _ _ _ x) i

variable {ι : Type} (T : ι → derivedCategory' A) [∀ i, IsCompactObject.{0} (T i)]

include C D E in
theorem split (hy : Lifts T Y) : Lifts T X ↔ Lifts T Z := by
  let i := C.embed E (Sum.elim some (fun _ ↦ none))
    (by rintro (j|k) x e <;> simp_all [Sum.elim])
  let j := D.embed E (Sum.elim (fun _ ↦ none) some)
    (by rintro (j|k) x e <;> simp_all [Sum.elim])
  have hp (x : J) : Sum.elim l r (.inl x) = l x := rfl
  have hq (x : K) : Sum.elim l r (.inr x) = r x := rfl
  let p := C.proj E .inl hp
  let q := D.proj E .inr hq
  refine lifts_split T i j p q ?_ ?_ ?_ ?_ ?_ hy
  · apply C.ext_hom
    intro x
    change C.m (p.toFun (i.toFun x)) = C.m x
    funext t
    dsimp only [p, i]
    rw [m_proj, m_embed]
    rfl
  · apply D.ext_hom
    intro x
    change D.m (q.toFun (j.toFun x)) = D.m x
    funext t
    dsimp only [q, j]
    rw [m_proj, m_embed]
    rfl
  · apply D.ext_hom
    intro x
    change D.m (q.toFun (i.toFun x)) = D.m 0
    funext t
    dsimp only [q, i]
    rw [m_proj, m_embed, map_zero]
    rfl
  · apply C.ext_hom
    intro x
    change C.m (p.toFun (j.toFun x)) = C.m 0
    funext t
    dsimp only [p, j]
    rw [m_proj, m_embed, map_zero]
    rfl
  · apply E.ext_hom
    intro x
    change E.m (i.toFun (p.toFun x) + j.toFun (q.toFun x)) = E.m x
    funext t
    dsimp only [i, p, j, q]
    cases t <;> simp [m_embed, m_proj]

end IntegralARC.Kernel.Chart
