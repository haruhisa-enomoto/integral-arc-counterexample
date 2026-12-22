/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Line.StrictOrbit
public import IntegralARC.Line.IntegralLineBaseChange
public import IntegralARC.Endomorphism.StableCharacter

/-! # From a strict returning orbit to an augmentation of infinite grade

Over each prime field and over the rationals, inflation across the square-zero
extension preserves the scalar derived endomorphisms of the mark. On the finite
line `stableHomEquivDerived` compares stable Hom with derived Hom. Strict
separation gives its degree-zero hypothesis for the mark, so its stable
endomorphisms are scalar.

The integral stable character then gives an augmentation of the opposite
endomorphism ring. Its module has infinite grade, the input for the wedge.
-/

@[expose] public noncomputable section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CategoryTheory.Triangulated CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedModule DifferentialGraded.Bimodule
open IntegralARC IntegralARC.BaseChange IntegralARC.Endomorphism IntegralARC.Lift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

universe u

/-! ## Scalar endomorphisms after inflation -/

section DerivedEnd

variable {k : Type u} [Field k]

/-- Scalar multiplication on `LineAlg.ofDG W` agrees with `dgSmul` under `LineAlg.toDGOfDGIso`. -/
lemma toDGOfDGIso_dgSmul {T : DifferentialGradedAlgebra.{u, u} k} {d : ℕ}
    [IsSupportedIn T d] (W : DifferentialGradedModule.{u, u, u} T)
    [LineAlg.IsSupportedInMod W d] (c : k) :
    (LineAlg.toDGFunctor (T := T) (d := d)).map
        (ModuleCat.ofHom (c • (LinearMap.id : Module.End (LineAlg T d) (LineAlg.OfDG d W)))) ≫
      (LineAlg.toDGOfDGIso (T := T) (d := d) W).hom =
    (LineAlg.toDGOfDGIso (T := T) (d := d) W).hom ≫ dgSmul c W := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext; intro x
  rfl

/-- For a degree-gap orbit `D`, the derived endomorphisms of `I P` in `D(T)` correspond bijectively
to the derived endomorphisms of `D.P` in `D(B)`, preserving `c ↦ dgSmul c`. -/
theorem scalar_derivedEnd_inflate_of_base
    {B : DifferentialGradedAlgebra.{u, u} k} {J : Bimodule B B} {d : ℕ}
    [IsSupportedIn B d] [IsSupportedIn (squareZeroExt B J) d]
    (D : DegreeGapOrbitData B J d)
    (hscalar : Function.Bijective (fun c : k ↦
      (toDerivedCategory' B).map (dgSmul c D.P))) :
    Function.Bijective (fun c : k ↦
      (toDerivedCategory' (squareZeroExt B J)).map (dgSmul c (SquareZeroExt.inflate B J D.P))) := by
  let T := squareZeroExt B J
  let I := derivedRestriction (SquareZeroExt.proj B J)
  let IP : derivedCategory' T := (toDerivedCategory' T).obj (SquareZeroExt.inflate B J D.P)
  let sqP : derivedCategory' T := (toDerivedCategory' T).obj (squareZeroTensor B J D.P)
  let proj : sqP ⟶ IP := (toDerivedCategory' T).map (SquareZeroTensor.proj B J D.P)
  -- The fibre of the projection is the inflated next mark.
  let K := (toDerivedCategory' T).obj (SquareZeroExt.inflate B J (tensorObj J D.P))
  let e : I.obj (D.E 1) ≅ K := D.inflateCofModelStepIso 0
  have hE1_zero : Subsingleton (K ⟶ IP) :=
    (Iso.homCongr e.symm ((shiftFunctorZero (derivedCategory' T) ℤ).symm.app IP)).subsingleton_congr.mpr
      (D.hom_inflate_orbit_inflate_eq_zero 1 0 (Or.inl Nat.one_pos))
  have hE1_one : Subsingleton (K⟦(1 : ℤ)⟧ ⟶ IP) :=
    ((shiftEquiv (derivedCategory' T) (1 : ℤ)).toAdjunction.homEquiv K IP).subsingleton_congr.mpr
      (e.symm.homFromEquiv.subsingleton_congr.mpr
        (D.hom_inflate_orbit_inflate_eq_zero 1 (-1) (Or.inl Nat.one_pos)))
  -- Precomposition with `proj : sqP ⟶ IP` is bijective `End_{D(T)}(IP) ≃ Hom_{D(T)}(sqP, IP)`.
  have hdist := SquareZeroTensor.isDistinguished B J D.P
  have hproj_bij : Function.Bijective (fun f : IP ⟶ IP ↦ proj ≫ f) := by
    constructor
    · intro f₁ f₂ hf
      dsimp only at hf
      have hsub : proj ≫ (f₁ - f₂) = 0 := by rw [Preadditive.comp_sub, hf, sub_self]
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ hdist (f₁ - f₂) hsub
      have hg0 : g = 0 := @Subsingleton.elim _ hE1_one g 0
      exact sub_eq_zero.mp (by rw [hg, hg0, comp_zero])
    · intro h
      have h0 : (toDerivedCategory' T).map (SquareZeroTensor.idealIncl B J D.P) ≫ h = 0 :=
        @Subsingleton.elim _ hE1_zero _ 0
      obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hdist h h0
      exact ⟨g, hg.symm⟩
  -- Identify `Hom_{D(T)}(sqP, IP) ≃ End_{D(B)}(D.P)` via `sqZeroDerivedHomEquiv`.
  let eRes : restrictScalars (SquareZeroExt.incl B J) (SquareZeroExt.inflate B J D.P) ≅ D.P :=
    { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hx ↦ hx, map_d := rfl }
      inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hx ↦ hx, map_d := rfl }
      hom_inv_id := DifferentialGradedModule.Hom.ext rfl
      inv_hom_id := DifferentialGradedModule.Hom.ext rfl }
  let eResD := (toDerivedCategory' B).mapIso eRes
  let eqB : (sqP ⟶ IP) ≃ ((toDerivedCategory' B).obj D.P ⟶ (toDerivedCategory' B).obj D.P) :=
    (sqZeroDerivedHomEquiv B J D.P D.hP_orth (SquareZeroExt.inflate B J D.P)).toEquiv.trans
      eResD.homToEquiv
  let compMap : (IP ⟶ IP) → ((toDerivedCategory' B).obj D.P ⟶ (toDerivedCategory' B).obj D.P) :=
    fun f ↦ eqB (proj ≫ f)
  have hcomp_bij : Function.Bijective compMap := eqB.bijective.comp hproj_bij
  refine (hcomp_bij.of_comp_iff' _).mp ?_
  convert hscalar using 1
  funext c
  dsimp only [Function.comp_apply, compMap, eqB, Equiv.trans_apply, proj]
  rw [← CategoryTheory.Functor.map_comp]
  change (sqZeroDerivedHomEquiv B J D.P D.hP_orth (SquareZeroExt.inflate B J D.P))
      ((toDerivedCategory' (squareZeroExt B J)).map
        (SquareZeroTensor.proj B J D.P ≫ dgSmul c (SquareZeroExt.inflate B J D.P))) ≫
      (toDerivedCategory' B).map eRes.hom = _
  rw [sqZeroDerivedHomEquiv_apply_map, ← CategoryTheory.Functor.map_comp]
  rfl

end DerivedEnd

/-! ## Stable Hom on the finite line -/

section StableHom

variable {k : Type u} [Field k] {T : DifferentialGradedAlgebra.{u, u} k}
  {d : ℕ} [IsSupportedIn T d] [Module.Finite k T.A]

private lemma comp_mem_throughRegular {A X Y : Type u} [Ring A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] {r : ℕ}
    (g : (Fin r → A) →ₗ[A] Y) (f : X →ₗ[A] (Fin r → A)) :
    g.comp f ∈ throughRegular A X Y := by
  let e (i : Fin r) := LinearMap.single A (fun _ : Fin r ↦ A) i
  let p (i : Fin r) : (Fin r → A) →ₗ[A] A := LinearMap.proj i
  have h : g.comp f = ∑ i : Fin r, (g.comp (e i)).comp ((p i).comp f) := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.single_apply,
      LinearMap.proj_apply, e, p, ← map_sum]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨_, _, rfl⟩

/-- If a map dies in the derived category, it lifts through any finite free
presentation of its target. Injectivity of the comparison in degree one
detects the obstruction to lifting. -/
lemma throughRegular_of_map_zero
    (X Y : ModuleCat.{u} (LineAlg T d))
    (hY : LineAlg.IsFiniteDimMod Y)
    (hc : ∀ Z : ModuleCat.{u} (LineAlg T d), LineAlg.IsFiniteDimMod Z →
      Function.Injective (extToDerived 1 (X := X) (Y := Z)))
    (f : X ⟶ Y) (hf : (toD T d).map f = 0) :
    f.hom ∈ throughRegular (LineAlg T d) X Y := by
  obtain ⟨r, S, h₂, rfl, hS, hΩ⟩ := exists_finFree_presentation Y hY
  have hδ : (Ext.mk₀ f).comp hS.extClass rfl = 0 := by
    apply hc S.X₁ hΩ
    rw [map_zero, extToDerived_covariant_δ 0 hS, extToDerived_zero_mk₀, hf, zero_comp, zero_comp]
  obtain ⟨e, he⟩ := Ext.covariant_sequence_exact₃ X hS (Ext.mk₀ f) rfl hδ
  obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective X S.X₂).2 e
  have h : u ≫ S.g = f := (Ext.mk₀_bijective X S.X₃).1 (by rwa [← Ext.mk₀_comp_mk₀])
  let i := eqToIso h₂
  rw [← h, ← show (u ≫ i.hom) ≫ i.inv ≫ S.g = u ≫ S.g by simp]
  exact comp_mem_throughRegular (i.inv ≫ S.g).hom (u ≫ i.hom).hom

/-- The finite line identifies stable Hom out of X with derived Hom as
soon as Ext¹ from X to acyclic modules and derived Hom from X to the
regular module vanish. Only the first vanishing is needed for fullness. -/
def stableHomEquivDerived (X Y : ModuleCat.{u} (LineAlg T d))
    (hX : LineAlg.IsFiniteDimMod X) (hY : LineAlg.IsFiniteDimMod Y)
    (hac : ∀ Z : ModuleCat.{u} (LineAlg T d), LineAlg.IsFiniteDimMod Z →
      LineAlg.IsAcyclicMod Z → Subsingleton (Ext.{u} X Z 1))
    (hreg : Subsingleton ((toD T d).obj X ⟶ (toDerivedCategory' T).obj (regularModule T))) :
    ((X →ₗ[LineAlg T d] Y) ⧸ throughRegular (LineAlg T d) X Y) ≃ₗ[ℤ]
      ((toD T d).obj X ⟶ (toD T d).obj Y) := by
  let Γ := LineAlg T d
  let F : (X →ₗ[Γ] Y) →ₗ[ℤ] ((toD T d).obj X ⟶ (toD T d).obj Y) :=
    ((toD T d).mapAddHom.comp ModuleCat.homAddEquiv.symm.toAddMonoidHom).toIntLinearMap
  have hc := extComparisonHolds_of_ext_one_acyclic X hX hac
  have hker : throughRegular Γ X Y = LinearMap.ker F := by
    refine le_antisymm ?_ (fun f hf ↦ throughRegular_of_map_zero X Y hY
      (fun Z hZ ↦ ((hc Z hZ).2 0).injective) (ModuleCat.ofHom f) hf)
    rw [throughRegular, Submodule.span_le]
    rintro _ ⟨g, h, rfl⟩
    let i := toDG_regular_iso_regularModule (T := T) (d := d)
    have hg : (toD T d).map (ModuleCat.ofHom g) = 0 :=
      (cancel_mono i.hom).mp (hreg.elim _ _)
    change (toD T d).map (ModuleCat.ofHom g ≫ ModuleCat.ofHom h) = 0
    rw [Functor.map_comp, hg, zero_comp]
  refine (Submodule.quotEquivOfEq _ _ hker).trans (F.quotKerEquivOfSurjective ?_)
  intro f
  let i := (shiftFunctorZero (derivedCategory' T) ℤ).app ((toD T d).obj Y)
  obtain ⟨e, he⟩ := (hc Y hY).1 (f ≫ i.inv)
  obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
  rw [extToDerived_zero_mk₀] at he
  exact ⟨g.hom, (cancel_mono i.inv).mp he⟩

@[simp] lemma stableHomEquivDerived_mk (X Y : ModuleCat.{u} (LineAlg T d))
    (hX : LineAlg.IsFiniteDimMod X) (hY : LineAlg.IsFiniteDimMod Y)
    (hac : ∀ Z : ModuleCat.{u} (LineAlg T d), LineAlg.IsFiniteDimMod Z →
      LineAlg.IsAcyclicMod Z → Subsingleton (Ext.{u} X Z 1))
    (hreg : Subsingleton ((toD T d).obj X ⟶ (toDerivedCategory' T).obj (regularModule T)))
    (f : X →ₗ[LineAlg T d] Y) :
    stableHomEquivDerived X Y hX hY hac hreg (Submodule.Quotient.mk f) =
      (toD T d).map (ModuleCat.ofHom f) := rfl

end StableHom

/-! ## Scalar stable endomorphisms of the mark -/

section StableEndIso

variable {k : Type u} [Field k]
variable {B : DifferentialGradedAlgebra.{u, u} k} {J : Bimodule B B} {d : ℕ}
variable [IsSupportedIn B d] [IsSupportedIn (squareZeroExt B J) d]

/-- For a degree-gap orbit `D` with strict separation `D.supJ < D.infP`
and scalar derived endomorphisms `End_{D(B)}(D.P) ≃ k`, the stable endomorphism unit map
`c ↦ mk (c • id)` from `k` to `Module.End Γ M ⧸ stableIdeal Γ M` is bijective. -/
theorem unit_stableEnd_bijective_of_degreeGap
    (D : DegreeGapOrbitData B J d)
    [Module.Finite k B.A] [Module.Finite k J.rightModule.M] [Module.Finite k D.P.M]
    (hstrict : D.supJ < D.infP)
    (hscalar : Function.Bijective (fun c : k ↦
      (toDerivedCategory' B).map (dgSmul c D.P))) :
    let T := squareZeroExt B J
    let Γ := LineAlg T d
    let M := LineAlg.OfDG d (SquareZeroExt.inflate B J D.P)
    Function.Bijective (fun c : k ↦
      Submodule.Quotient.mk (p := stableIdeal Γ M) (c • (LinearMap.id : Module.End Γ M))) := by
  let T := squareZeroExt B J
  let Γ := LineAlg T d
  let _ : LineAlg.IsSupportedInMod (SquareZeroExt.inflate B J D.P) d := D.hP_supp
  let M : ModuleCat.{u} Γ := LineAlg.ofDG (T := T) (d := d) (SquareZeroExt.inflate B J D.P)
  have hTfin : Module.Finite k T.A := by
    let e : (B.A × J.rightModule.M) ≃ₗ[k] T.A :=
      { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun x ↦ (x.fst, x.snd),
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv e
  have hMfin : LineAlg.IsFiniteDimMod (T := T) (d := d) M := by
    have hsmul : ∀ (c : k) (x : D.P.M),
        (algebraMap k Γ c • (⟨x⟩ : LineAlg.OfDG d (SquareZeroExt.inflate B J D.P))).val = c • x := by
      intro c x
      rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]; rfl
    let _ : Module k M := Module.compHom M (algebraMap k Γ)
    let e : D.P.M ≃ₗ[k] M :=
      { toFun := fun x ↦ ⟨x⟩, invFun := fun x ↦ x.val,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl,
        map_smul' := fun c x ↦ LineAlg.OfDG.ext (hsmul c x).symm }
    exact Module.Finite.equiv e
  have hExt1_ac : ∀ S₀ : ModuleCat.{u} Γ, LineAlg.IsFiniteDimMod (T := T) (d := d) S₀ →
      LineAlg.IsAcyclicMod (T := T) (d := d) S₀ → Subsingleton (Ext.{u} M S₀ 1) :=
    fun S₀ _ hS₀ ↦ ext_one_acyclic_of_degreeGap D.supJ D.supP D.hgap D.hJ_top D.P
      D.hP_top D.hP_gsp D.hP_orth S₀ hS₀
  let eM : (toD T d).obj M ≅ (toDerivedCategory' T).obj (SquareZeroExt.inflate B J D.P) :=
    (toDerivedCategory' T).mapIso (LineAlg.toDGOfDGIso (T := T) (d := d) (SquareZeroExt.inflate B J D.P))
  -- The strict inequality is needed only to include degree zero.
  have hreg : Subsingleton ((toD T d).obj M ⟶ (toDerivedCategory' T).obj (regularModule T)) :=
    (Iso.homCongr eM ((shiftFunctorZero (derivedCategory' T) ℤ).symm.app _)).subsingleton_congr.mpr
      (D.hom_inflate_regular_eq_zero_of_gap 0 (by simpa using hstrict))
  let q := stableHomEquivDerived M M hMfin hMfin hExt1_ac hreg
  refine (((Iso.homCongr eM eM).bijective.comp q.bijective).of_comp_iff' _).mp ?_
  convert scalar_derivedEnd_inflate_of_base D hscalar using 1
  funext c
  let eDG := LineAlg.toDGOfDGIso (T := T) (d := d) (SquareZeroExt.inflate B J D.P)
  change (toDerivedCategory' T).map eDG.inv ≫
      (toDerivedCategory' T).map ((LineAlg.toDGFunctor (T := T) (d := d)).map
        (ModuleCat.ofHom (c • (LinearMap.id : Module.End Γ M)))) ≫
      (toDerivedCategory' T).map eDG.hom =
    (toDerivedCategory' T).map (dgSmul c (SquareZeroExt.inflate B J D.P))
  rw [← (toDerivedCategory' T).map_comp, toDGOfDGIso_dgSmul, (toDerivedCategory' T).map_comp,
    ← Category.assoc, ← (toDerivedCategory' T).map_comp, Iso.inv_hom_id,
    (toDerivedCategory' T).map_id, Category.id_comp]

end StableEndIso

/-! ## Transport of the scalar condition and integral assembly -/

section IntegralAssembly

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Transport bijectivity of `c ↦ mk (c • id)` in `Module.End A M ⧸ stableIdeal A M`
along a `k`-algebra equivalence `eA : A₁ ≃ₐ[k] A₂` and an intertwining additive equivalence
`eM : M₁ ≃+ M₂`. -/
lemma unit_stableEnd_bijective_of_algEquiv {k : Type} [Field k]
    {A₁ A₂ : Type} [Ring A₁] [Ring A₂] [Algebra k A₁] [Algebra k A₂]
    {M₁ M₂ : Type} [AddCommGroup M₁] [Module A₁ M₁] [Module k M₁] [IsScalarTower k A₁ M₁]
    [AddCommGroup M₂] [Module A₂ M₂] [Module k M₂] [IsScalarTower k A₂ M₂]
    (eA : A₁ ≃ₐ[k] A₂) (eM : M₁ ≃+ M₂)
    (hsmul : ∀ (a : A₁) (m : M₁), eM (a • m) = eA a • eM m)
    (hbij : Function.Bijective (fun c : k ↦
      Submodule.Quotient.mk (p := stableIdeal A₂ M₂) (c • (LinearMap.id : Module.End A₂ M₂)))) :
    Function.Bijective (fun c : k ↦
      Submodule.Quotient.mk (p := stableIdeal A₁ M₁) (c • (LinearMap.id : Module.End A₁ M₁))) := by
  let i : M₁ ≃ₛₗ[RingHomClass.toRingHom eA.toRingEquiv] M₂ :=
    { eM with map_smul' := hsmul }
  let q : (Module.End A₁ M₁ ⧸ stableIdeal A₁ M₁) ≃ₗ[ℤ] (Module.End A₂ M₂ ⧸ stableIdeal A₂ M₂) :=
    stableHomCongr eA.toRingEquiv i i
  refine (q.bijective.of_comp_iff' _).mp ?_
  convert hbij using 1
  funext c
  change Submodule.Quotient.mk (p := stableIdeal A₂ M₂)
    (i.conjRingEquiv (c • (LinearMap.id : Module.End A₁ M₁))) = _
  congr 1
  ext y
  change eM (c • eM.symm y) = c • y
  rw [← algebraMap_smul A₁, ← algebraMap_smul A₂, hsmul, eA.commutes, eM.apply_symm_apply]

namespace StrictIntegralReturningOrbit

variable (S : StrictIntegralReturningOrbit)

/-- From a `StrictIntegralReturningOrbit`, produce the finite-free augmented `ℤ`-algebra
`(A₀, ε₀)` whose rank-one augmentation module has infinite grade over `ℤ`. -/
theorem exists_integral_infiniteGrade (S : StrictIntegralReturningOrbit) :
    ∃ (A₀ : Type) (_ : Ring A₀) (_ : Module.Free ℤ A₀) (_ : Module.Finite ℤ A₀) (ε₀ : A₀ →+* ℤ),
      InfiniteGrade (BaseAlg ℤ A₀) (ModuleCat.of (BaseAlg ℤ A₀) (AugMod ε₀ ℤ)) := by
  let I := S.toIntegralReturningOrbit
  let _ := I.supported
  let _ := I.extensionSupported
  let _ := I.extensionFree
  let _ := I.extensionFinite
  let _ := I.markSupported
  let _ := isSupportedInMod_inflate ℤ (homDualBimodule I.T) I.P (d := I.d)
  let T₀ : DifferentialGradedAlgebra.{0, 0} ℤ := squareZeroExt I.D.toDGA (homDualBimodule I.T)
  let M₀ : DifferentialGradedModule.{0, 0, 0} T₀ := SquareZeroExt.inflate I.D.toDGA (homDualBimodule I.T) I.P
  have hP := hasFiniteVertexCell_free_finite_bounded I.D I.markCell
  have hmodP : AddCommGroup.toIntModule I.P.M = I.P.module := Subsingleton.elim _ _
  have hM0_free : Module.Free ℤ M₀.M := by
    change @Module.Free ℤ I.P.M _ _ (AddCommGroup.toIntModule _); rw [hmodP]; exact hP.1
  have hM0_fin : Module.Finite ℤ M₀.M := by
    change @Module.Finite ℤ I.P.M _ _ (AddCommGroup.toIntModule _); rw [hmodP]; exact hP.2.1
  let Λ : Type 0 := AsRing (LineAlg T₀ I.d)
  let M : Type 0 := AsLineMod I.d M₀
  have ⟨hΛ_fin, hΛ_free⟩ := lineAlg_finite_free_int T₀ I.d
  have ⟨hM_fin, hM_free⟩ := ofDG_finite_free_int (d := I.d) M₀
  have _ : Module.Free ℤ Λ := hΛ_free
  have _ : Module.Finite ℤ Λ := hΛ_fin
  have _ : Module.Free ℤ M := hM_free
  have _ : Module.Finite ℤ M := hM_fin
  -- Helper: over any field `k` with an orbit `O` and scalar derived End, `unit` on `BaseMod k Λ M` is bijective.
  have hunit_field : ∀ (k : Type) [Field k] (O : FieldReturningOrbit k I.D I.T I.P),
      Function.Bijective (fun c : k ↦
        (toDerivedCategory' (baseChangeDGA k I.D.toDGA)).map (dgSmul c (baseChangeDGMod k I.P))) →
      Function.Bijective (fun c : k ↦
        Submodule.Quotient.mk (p := stableIdeal (BaseAlg k Λ) (BaseMod k Λ M))
          (c • (LinearMap.id : Module.End (BaseAlg k Λ) (BaseMod k Λ M)))) := by
    intro k _ O hsc
    let _ := instIsSupportedInBaseChangeDGA k T₀ (d := I.d)
    let _ := instIsSupportedInBaseChangeDGA k I.D.toDGA (d := I.d)
    let _ := isSupportedIn_squareZeroExt_baseChange k I.D.toDGA (homDualBimodule I.T) (d := I.d)
    let C := baseChangeDGA k I.D.toDGA
    let K := baseChangeBimodule k (homDualBimodule I.T)
    let Dk := I.orbitData k O
    have hPk := baseChangeDGMod_hasFiniteVertexCell k I.D I.markCell
    have hTk := baseChangeDGMod_hasFiniteVertexCell k I.D I.kernelCell
    have _ : Module.Finite k C.A := Module.Finite.of_basis (baseChangeFD k I.D).basis
    have _ : Module.Finite k K.rightModule.M := by
      have h := (homDualModule_free_finite (baseChangeFD k I.D) (baseChangeBimodule k I.T) hTk).2
      let i := baseChangeBimodule_homDual_iso k I.D I.T I.kernelCell
      let e : K.rightModule.M ≃ₗ[k] (homDualModule (baseChangeBimodule k I.T)).M :=
        LinearEquiv.ofLinearMap i.hom.rightHom.toFun i.inv.rightHom.toFun
          (congrArg (fun f ↦ f.rightHom.toFun) i.inv_hom_id)
          (congrArg (fun f ↦ f.rightHom.toFun) i.hom_inv_id)
      exact @Module.Finite.equiv _ _ _ _ _ _ _ _ h e.symm
    have _ : Module.Finite k Dk.P.M :=
      (hasFiniteVertexCell_free_finite_bounded (baseChangeFD k I.D) hPk).2.1
    let _ : LineAlg.IsSupportedInMod
        (SquareZeroExt.inflate (baseChangeDGA k I.D.toDGA)
          (baseChangeBimodule k (homDualBimodule I.T)) (baseChangeDGMod k I.P)) I.d := Dk.hP_supp
    have hbij_line := unit_stableEnd_bijective_of_degreeGap Dk S.strictSeparation hsc
    -- Compose the two `k`-algebra equivalences `BaseAlg k Λ ≃ₐ[k] LineAlg (baseChangeDGA k T₀) I.d ≃ₐ[k] LineAlg (squareZeroExt C K) I.d`.
    let eA : BaseAlg k Λ ≃ₐ[k] LineAlg (squareZeroExt C K) I.d :=
      (baseAlgLineAlgEquiv k T₀ I.d).trans
        (baseChangeSquareZeroLineEquiv (d := I.d) k I.D.toDGA (homDualBimodule I.T))
    let eM : BaseMod k Λ M ≃+ LineAlg.OfDG I.d (SquareZeroExt.inflate C K Dk.P) :=
      (baseModOfDGAddEquiv k I.d M₀).trans
        (LineAlg.ofDGAddEquiv (baseChangeInflateAddEquiv k I.D.toDGA (homDualBimodule I.T) I.P))
    have hsmul : ∀ (a : BaseAlg k Λ) (x : BaseMod k Λ M), eM (a • x) = eA a • eM x := by
      intro a x
      change LineAlg.ofDGAddEquiv (baseChangeInflateAddEquiv k I.D.toDGA (homDualBimodule I.T) I.P)
          (baseModOfDGAddEquiv k I.d M₀ (a • x)) =
        baseChangeSquareZeroLineEquiv (d := I.d) k I.D.toDGA (homDualBimodule I.T)
          (baseAlgLineAlgEquiv k T₀ I.d a) •
          LineAlg.ofDGAddEquiv (baseChangeInflateAddEquiv k I.D.toDGA (homDualBimodule I.T) I.P)
            (baseModOfDGAddEquiv k I.d M₀ x)
      rw [baseModOfDGAddEquiv_map_smul, baseChangeInflateLineAddEquiv_map_smul]
    exact unit_stableEnd_bijective_of_algEquiv eA eM hsmul hbij_line
  -- Verify `Ext^{m+1}_{Λ_p}((Λ × M)_p, (Λ × M)_p) = 0` for every prime `p`.
  have hext : ∀ (p : ℕ) [Fact p.Prime] (m : ℕ),
      Subsingleton (Ext (BaseMod.cat (ZMod p) Λ (Λ × M))
        (BaseMod.cat (ZMod p) Λ (Λ × M)) (m + 1)) := by
    intro p _ m
    let _ := instIsSupportedInBaseChangeDGA (ZMod p) T₀ (d := I.d)
    have hpres := (I.presentation (ZMod p) (I.prime p)).some.arc_conditions.2 m
    let eA := (baseAlgLineAlgEquiv (ZMod p) T₀ I.d).toRingEquiv
    let eM := baseModOfDGAddEquiv (ZMod p) I.d M₀
    have hsmul := baseModOfDGAddEquiv_map_smul (ZMod p) I.d M₀
    have hMM : Subsingleton (Ext (ModuleCat.of (BaseAlg (ZMod p) Λ) (BaseMod (ZMod p) Λ M))
        (ModuleCat.of (BaseAlg (ZMod p) Λ) (BaseMod (ZMod p) Λ M)) (m + 1)) :=
      (ext_subsingleton_iff_of_ringEquiv eA eM hsmul eM hsmul (m + 1)).mpr hpres.1
    have hMΛ : Subsingleton (Ext (ModuleCat.of (BaseAlg (ZMod p) Λ) (BaseMod (ZMod p) Λ M))
        (ModuleCat.of (BaseAlg (ZMod p) Λ) (BaseAlg (ZMod p) Λ)) (m + 1)) :=
      (ext_subsingleton_iff_of_ringEquiv eA eM hsmul eA.toAddEquiv eA.map_mul (m + 1)).mpr hpres.2
    have hProd := ext_prod_subsingleton m hMM hMΛ
    let eP : BaseMod.cat (ZMod p) Λ (Λ × M) ≅
        ModuleCat.of (BaseAlg (ZMod p) Λ) (BaseAlg (ZMod p) Λ × BaseMod (ZMod p) Λ M) :=
      (prodBaseEquiv (Λ := Λ) (M := M) (ZMod p)).toModuleIso
    exact ext_subsingleton_of_iso eP eP (m + 1) hProd
  -- Apply `StableCharacter.exists_infiniteGrade_augmentation`.
  obtain ⟨hEndFin, hEndFree⟩ := endOp_finite_free_int (Λ := Λ) (M := M)
  obtain ⟨ε₀, _, hGrade⟩ :=
    exists_infiniteGrade_augmentation (Λ := Λ) (M := M) hext
      (hunit_field ℚ I.rational S.rationalScalarEnd)
      (fun p _ ↦ hunit_field (ZMod p) (I.prime p) (S.primeScalarEnd p))
  exact ⟨EndOp Λ M, inferInstance, hEndFree, hEndFin, ε₀, hGrade ℤ⟩

end StrictIntegralReturningOrbit

end IntegralAssembly

end IntegralARC.Line
