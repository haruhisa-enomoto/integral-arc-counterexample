module

public import IntegralARC.Kernel.CellTensorExact
public import IntegralARC.Kernel.IdempotentCorner

/-! # Induction over finite cells

A property of DG modules that is invariant in the derived category, contains the zero objects,
and is closed under shifts, cones, finite direct sums and retracts holds for `J ⊗ K` for every
finite cell `K`, once it holds for the right module of `J` (`CellClosed.tensorObj`). Vanishing
of all maps out of a module into the shifts of a fixed object, and of all maps from the shifts
of a fixed object into a module, are such properties (`cellClosed_homOut`, `cellClosed_homIn`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open IntegralARC.Lift

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

section Shift

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Vanishing of maps `X ⟶ Y⟦m⟧` for all `m` gives vanishing of maps `X⟦k⟧ ⟶ Y⟦n⟧`. -/
theorem shift_hom_eq_zero {X Y : C} (h : ∀ (m : ℤ) (g : X ⟶ Y⟦m⟧), g = 0) (k n : ℤ)
    (f : X⟦k⟧ ⟶ Y⟦n⟧) : f = 0 := by
  have h1 := h (n + -k) ((shiftFunctorCompIsoId C k (-k) (add_neg_cancel k)).inv.app X ≫
    (shiftFunctor C (-k)).map f ≫ (shiftFunctorAdd' C n (-k) (n + -k) rfl).inv.app Y)
  have h2 : (shiftFunctor C (-k)).map f = 0 := by
    simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] using h1
  exact (shiftFunctor C (-k)).map_injective (h2.trans ((shiftFunctor C (-k)).map_zero _ _).symm)

/-- Vanishing of maps `Y⟦m⟧ ⟶ X` for all `m` gives vanishing of maps `Y⟦n⟧ ⟶ X⟦k⟧`. -/
theorem shift_hom_eq_zero' {X Y : C} (h : ∀ (m : ℤ) (g : Y⟦m⟧ ⟶ X), g = 0) (k n : ℤ)
    (f : Y⟦n⟧ ⟶ X⟦k⟧) : f = 0 := by
  have h1 := h (n + -k) ((shiftFunctorAdd' C n (-k) (n + -k) rfl).hom.app Y ≫
    (shiftFunctor C (-k)).map f ≫ (shiftFunctorCompIsoId C k (-k) (add_neg_cancel k)).hom.app X)
  have h2 : (shiftFunctor C (-k)).map f = 0 := by
    simpa only [Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero] using h1
  exact (shiftFunctor C (-k)).map_injective (h2.trans ((shiftFunctor C (-k)).map_zero _ _).symm)

end Shift

section Closed

variable {B : DifferentialGradedAlgebra.{0, 0} R}

/-- A property of DG modules closed under the operations building finite cells. -/
structure CellClosed (P : DifferentialGradedModule.{0, 0, 0} B → Prop) : Prop where
  iso : ∀ {X Y : DifferentialGradedModule.{0, 0, 0} B},
    Nonempty (UpperIdem.dQ X ≅ UpperIdem.dQ Y) → P X → P Y
  zero : ∀ X, IsZero (UpperIdem.dQ X) → P X
  shift : ∀ X (n : ℤ), P X → P (DifferentialGradedModule.shift X n)
  cone : ∀ {X Y : DifferentialGradedModule.{0, 0, 0} B} (f : X ⟶ Y), P X → P Y → P (coneModule f)
  sum : ∀ {m : ℕ} (G : Fin m → DifferentialGradedModule.{0, 0, 0} B), (∀ k, P (G k)) →
    P (directSumObj G)
  retract : ∀ {X Y : DifferentialGradedModule.{0, 0, 0} B} (i : X ⟶ Y) (p : Y ⟶ X),
    i ≫ p = 𝟙 X → P Y → P X

private lemma mappingConeTriangle_mem'' {C : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} C} (f : K ⟶ L) :
    mappingConeTriangle f ∈ distTriang (HomotopyCategory C) := by
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle f
  exact isomorphic_distinguished _ (associatedTriangle_mem_distTriang C f' g' hfg') _ e_cone.symm

/-- **Cell induction for tensor products.** -/
theorem CellClosed.tensorObj {P : DifferentialGradedModule.{0, 0, 0} B → Prop} (hP : CellClosed P)
    (A : FiniteDirectedDGA R) (J : Bimodule A.toDGA B) (hJ : P J.rightModule)
    {K : DifferentialGradedModule.{0, 0, 0} A.toDGA} (hK : A.HasFiniteVertexCell K) :
    P (tensorObj' J K) := by
  let H := toHomotopyCategory B
  let Q := (quasiIsomorphisms' B).Q
  induction hK with
  | @of_subsingleton K h =>
    refine hP.zero _ ?_
    have h1 : 𝟙 (tensorObj' J K) = 0 := by
      refine tensorObj_hom_ext' J K _ _ fun x y ↦ ?_
      rw [@Subsingleton.elim _ h x 0]
      change ((tensorDGFunctor J).pure K).toLinearMap 0 y = (0 : tensorObj' J K ⟶ _).toFun _
      rw [map_zero, LinearMap.zero_apply]
      rfl
    let QH := H ⋙ Q
    change IsZero (QH.obj (tensorObj' J K))
    rw [IsZero.iff_id_eq_zero, ← QH.map_id, h1, QH.map_zero]
  | vertexProj i =>
    have hreg : P (tensorObj' J (regularModule A.toDGA)) :=
      hP.iso ⟨Q.mapIso (H.mapIso (tensorRegularIso J).val.symm)⟩ hJ
    refine hP.retract ((tensorCompFunctor J).map (A.vertexProjIncl i))
      ((tensorCompFunctor J).map (A.vertexProjProj i)) ?_ hreg
    have := congrArg (tensorCompFunctor J).map (A.vertexProjIncl_comp_proj i)
    rw [Functor.map_comp] at this
    exact this.trans ((tensorCompFunctor J).map_id _)
  | @shift K _ n ih =>
    exact hP.iso ⟨Q.mapIso (H.mapIso (tensorShiftIso J K n).val)⟩ (hP.shift _ n ih)
  | @directSumFin m G _ ih =>
    let e : tensorObj' J (directSumObj G) ≅ directSumObj (fun k ↦ tensorObj' J (G k)) :=
      IsColimit.coconePointUniqueUpToIso (isColimit_tensorCompFunctor_directSumCofan J G)
        (isColimit_directSumObj (fun k ↦ tensorObj' J (G k)))
    exact hP.iso ⟨Q.mapIso (H.mapIso e.symm)⟩ (hP.sum _ ih)
  | @cone K L f _ _ ihK ihL =>
    have hc := hP.cone ((tensorCompFunctor J).map f) ihK ihL
    obtain ⟨_, _⟩ := tensorHomotopyFunctor_isTriangulated' J
    let F := tensorHomotopyFunctor J
    let α := tensorCompFunctor_quotient J
    have hT₁ := F.map_distinguished _ (mappingConeTriangle_mem'' f)
    have hT₂ := mappingConeTriangle_mem'' ((tensorCompFunctor J).map f)
    let eArr : Arrow.mk (F.mapTriangle.obj (mappingConeTriangle f)).mor₁ ≅
        Arrow.mk (mappingConeTriangle ((tensorCompFunctor J).map f)).mor₁ :=
      Arrow.isoMk (α.app K).symm (α.app L).symm (α.inv.naturality f).symm
    obtain ⟨eT⟩ := exists_iso_of_arrow_iso _ _ hT₁ hT₂ eArr
    exact hP.iso ⟨(Q.mapIso (α.app (coneModule f) ≪≫ Triangle.π₃.mapIso eT)).symm⟩ hc
  | @iso K L e _ ih =>
    exact hP.iso ⟨Q.mapIso (H.mapIso ((tensorCompFunctor J).mapIso e))⟩ ih

end Closed

end IntegralARC.Kernel

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule
open IntegralARC.Lift

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

section Hom

variable {B : DifferentialGradedAlgebra.{0, 0} R}

instance : HasFiniteBiproducts (DifferentialGradedModule.{0, 0, 0} B) :=
  HasFiniteBiproducts.of_hasFiniteCoproducts

/-- `Q(X[n]) ≅ Q(X)[n]`. -/
def dQShiftIso (X : DifferentialGradedModule.{0, 0, 0} B) (n : ℤ) :
    UpperIdem.dQ (DifferentialGradedModule.shift X n) ≅ (UpperIdem.dQ X)⟦n⟧ :=
  eqToIso (congrArg (quasiIsomorphisms' B).Q.obj
      (CategoryTheory.Quotient.functor_obj_shift (homotopyRel B) ℤ X n).symm) ≪≫
    ((quasiIsomorphisms' B).Q.commShiftIso n).app _

/-- `Q` of a finite direct sum is the biproduct. -/
def dQDirectSumIso {m : ℕ} (G : Fin m → DifferentialGradedModule.{0, 0, 0} B) :
    UpperIdem.dQ (directSumObj G) ≅ ⨁ (fun k ↦ UpperIdem.dQ (G k)) :=
  (toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).mapIso
      (IsColimit.coconePointUniqueUpToIso (isColimit_directSumObj G) (coproductIsCoproduct G) ≪≫
        (biproduct.isoCoproduct G).symm) ≪≫
    (toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).mapBiproduct G

/-- All maps from `X` into the shifts of `Y` vanish. -/
def HomOutZero (Y : derivedCategory' B) (X : DifferentialGradedModule.{0, 0, 0} B) : Prop :=
  ∀ (n : ℤ) (f : UpperIdem.dQ X ⟶ Y⟦n⟧), f = 0

/-- All maps from the shifts of `Y` into `X` vanish. -/
def HomInZero (Y : derivedCategory' B) (X : DifferentialGradedModule.{0, 0, 0} B) : Prop :=
  ∀ (n : ℤ) (f : Y⟦n⟧ ⟶ UpperIdem.dQ X), f = 0

private lemma coneTriangle_dist {X X' : DifferentialGradedModule.{0, 0, 0} B} (g : X ⟶ X') :
    (quasiIsomorphisms' B).Q.mapTriangle.obj (mappingConeTriangle g) ∈ distTriang _ := by
  refine (quasiIsomorphisms' B).Q.map_distinguished _ ?_
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle g
  exact isomorphic_distinguished _ (associatedTriangle_mem_distTriang B f' g' hfg') _ e_cone.symm

theorem cellClosed_homOut (Y : derivedCategory' B) : CellClosed (HomOutZero Y) where
  iso := by
    rintro X X' ⟨e⟩ h n f
    have := h n (e.hom ≫ f)
    simpa only [Preadditive.IsIso.comp_left_eq_zero] using this
  zero X hX n f := hX.eq_of_src _ _
  shift X k h n f := by
    have := shift_hom_eq_zero h k n ((dQShiftIso X k).inv ≫ f)
    simpa only [Preadditive.IsIso.comp_left_eq_zero] using this
  cone := by
    intro X X' g hX hX' n f
    obtain ⟨f', hf'⟩ := Triangle.yoneda_exact₃ _ (coneTriangle_dist g) f (hX' n _)
    rw [hf', shift_hom_eq_zero hX 1 n f']
    exact comp_zero
  sum := by
    intro m G hG n f
    have : (dQDirectSumIso G).inv ≫ f = 0 := biproduct.hom_ext' _ _ fun k ↦ by
      rw [comp_zero]; exact hG k n _
    simpa only [Preadditive.IsIso.comp_left_eq_zero] using this
  retract := by
    intro X X' i p hip h n f
    have : f = (toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).map i ≫
        ((toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).map p ≫ f) := by
      rw [← Category.assoc, ← Functor.map_comp, hip]
      exact (Category.id_comp f).symm.trans (congrArg (· ≫ f) ((toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).map_id X).symm)
    rw [this, h n (_ ≫ f), comp_zero]

theorem cellClosed_homIn (Y : derivedCategory' B) : CellClosed (HomInZero Y) where
  iso := by
    rintro X X' ⟨e⟩ h n f
    have := h n (f ≫ e.inv)
    simpa only [Preadditive.IsIso.comp_right_eq_zero] using this
  zero X hX n f := hX.eq_of_tgt _ _
  shift X k h n f := by
    have := shift_hom_eq_zero' h k n (f ≫ (dQShiftIso X k).hom)
    simpa only [Preadditive.IsIso.comp_right_eq_zero] using this
  cone := by
    intro X X' g hX hX' n f
    obtain ⟨f', hf'⟩ := Triangle.coyoneda_exact₃ _ (coneTriangle_dist g) f
      (shift_hom_eq_zero' hX 1 n _)
    rw [hf', hX' n f']
    exact zero_comp
  sum := by
    intro m G hG n f
    have : f ≫ (dQDirectSumIso G).hom = 0 := biproduct.hom_ext _ _ fun k ↦ by
      rw [zero_comp, Category.assoc]; exact hG k n _
    simpa only [Preadditive.IsIso.comp_right_eq_zero] using this
  retract := by
    intro X X' i p hip h n f
    have : f = (f ≫ (toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).map i) ≫
        (toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).map p := by
      rw [Category.assoc, ← Functor.map_comp, hip]
      exact (Category.comp_id f).symm.trans (congrArg (f ≫ ·) ((toHomotopyCategory B ⋙ (quasiIsomorphisms' B).Q).map_id X).symm)
    rw [this, h n (f ≫ _), zero_comp]

end Hom

section Restrict

variable {A C : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom C)

/-- Derived restriction of `Q Z` is `Q` of the restriction. -/
def dQRestrictIso (Z : DifferentialGradedModule.{0, 0, 0} C) :
    (derivedRestriction φ).obj (UpperIdem.dQ Z) ≅ UpperIdem.dQ (restrictScalars φ Z) :=
  (derivedRestrictionFactorization φ).app ((toHomotopyCategory C).obj Z)

/-- A cell-closed property pulls back along restriction of scalars. -/
theorem CellClosed.restrict {P : DifferentialGradedModule.{0, 0, 0} A → Prop} (hP : CellClosed P) :
    CellClosed (fun Z : DifferentialGradedModule.{0, 0, 0} C ↦ P (restrictScalars φ Z)) where
  iso := by
    rintro X Y ⟨e⟩ h
    exact hP.iso ⟨(dQRestrictIso φ X).symm ≪≫ (derivedRestriction φ).mapIso e ≪≫ dQRestrictIso φ Y⟩ h
  zero X hX := hP.zero _ (((derivedRestriction φ).map_isZero hX).of_iso (dQRestrictIso φ X).symm)
  shift X n h := hP.shift _ n h
  cone f hX hY := hP.cone ((restrictScalarsFunctor φ).map f) hX hY
  sum G hG := hP.sum (fun k ↦ restrictScalars φ (G k)) hG
  retract i p hip h := hP.retract ((restrictScalarsFunctor φ).map i)
    ((restrictScalarsFunctor φ).map p)
    (((restrictScalarsFunctor φ).map_comp i p).symm.trans
      ((congrArg (restrictScalarsFunctor φ).map hip).trans ((restrictScalarsFunctor φ).map_id _))) h

end Restrict

end IntegralARC.Kernel
