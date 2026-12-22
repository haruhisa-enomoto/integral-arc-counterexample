/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Endomorphism.TensorCoinduction

/-! # Infinite grade under external tensor product

If X₁ has infinite grade over S₁, then Ext from X₁ ⊠ X₂ to S₁ ⊠ Y₂
vanishes in every degree under the finiteness and freeness hypotheses
below. The proof uses induction and dimension shift. Exchanging the two
factors yields the other orientation used in the wedge construction.
-/

@[expose] public section

universe u

open CategoryTheory Abelian Limits IntegralARC.Endomorphism
open scoped TensorProduct

namespace IntegralARC

section Vanishing

/-- Finite products in the second variable preserve `Ext = 0`. -/
lemma ext_subsingleton_pi_right {A : Type u} [Ring A]
    (X : ModuleCat.{u} A) (Y : Type u) [AddCommGroup Y] [Module A Y]
    {n : ℕ} (hY : Subsingleton (Ext X (ModuleCat.of A Y) n)) :
    ∀ (m : ℕ), Subsingleton (Ext X (ModuleCat.of A (Fin m → Y)) n) := by
  intro m
  induction m with
  | zero =>
    have hzero : IsZero (ModuleCat.of A (Fin 0 → Y)) := by
      rw [IsZero.iff_id_eq_zero]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
      ext i; exact Fin.elim0 i
    refine ⟨fun a b ↦ ?_⟩
    have : ∀ c : Ext X (ModuleCat.of A (Fin 0 → Y)) n, c = 0 := fun c ↦ by
      rw [← Ext.comp_mk₀_id c, hzero.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.comp_zero]
    rw [this a, this b]
  | succ m ih =>
    let f : ModuleCat.of A Y ⟶ ModuleCat.of A (Fin (m + 1) → Y) := ModuleCat.ofHom
      { toFun := fun y i ↦ Fin.cases y (fun _ ↦ 0) i
        map_add' := fun a b ↦ by ext i; cases i using Fin.cases <;> simp
        map_smul' := fun r a ↦ by ext i; cases i using Fin.cases <;> simp }
    let g : ModuleCat.of A (Fin (m + 1) → Y) ⟶ ModuleCat.of A (Fin m → Y) := ModuleCat.ofHom
      { toFun := fun v j ↦ v j.succ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfg : f ≫ g = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; ext j; rfl
    let S : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk f g hfg
    have hS : S.ShortExact := by
      refine shortExact_of_injective_surjective_exact S ?_ ?_ ?_
      · intro a b hab
        have := congrFun hab 0
        simpa [S, f] using this
      · intro w
        refine ⟨Fin.cases 0 w, ?_⟩
        ext j; rfl
      · intro v hv
        refine ⟨v 0, ?_⟩
        ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact (congrFun hv j).symm
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ c : Ext X (ModuleCat.of A (Fin (m + 1) → Y)) n, c = 0 := fun c ↦ by
      have hgc : c.comp (Ext.mk₀ S.g) (add_zero n) = 0 := Subsingleton.elim _ _
      obtain ⟨d, hd⟩ := Ext.covariant_sequence_exact₂ X hS c hgc
      have hd0 : d = 0 := Subsingleton.elim d 0
      rw [← hd, hd0, Ext.zero_comp]
    rw [h0 a, h0 b]

/-- Finite products indexed by a `Fintype` in the second variable preserve `Ext = 0`. -/
lemma ext_subsingleton_fintype_pi_right {A : Type u} [Ring A]
    (X : ModuleCat.{u} A) (Y : Type u) [AddCommGroup Y] [Module A Y]
    (ι : Type u) [Fintype ι]
    {n : ℕ} (hY : Subsingleton (Ext X (ModuleCat.of A Y) n)) :
    Subsingleton (Ext X (ModuleCat.of A (ι → Y)) n) := by
  have := ext_subsingleton_pi_right X Y hY (Fintype.card ι)
  let e : (ι → Y) ≃ₗ[A] (Fin (Fintype.card ι) → Y) :=
    LinearEquiv.funCongrLeft A Y (Fintype.equivFin ι).symm
  let iso : ModuleCat.of A (ι → Y) ≅ ModuleCat.of A (Fin (Fintype.card ι) → Y) :=
    LinearEquiv.toModuleIso e
  refine ⟨fun a b ↦ ?_⟩
  have h1 : a.comp (Ext.mk₀ iso.hom) (add_zero n) = b.comp (Ext.mk₀ iso.hom) (add_zero n) :=
    Subsingleton.elim _ _
  have h2 := congrArg (fun z ↦ z.comp (Ext.mk₀ iso.inv) (add_zero n)) h1
  simpa [Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (add_zero n),
    Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id] using h2

/-- Finite products in the first variable preserve `Ext = 0`. -/
lemma ext_subsingleton_pi_left {A : Type u} [Ring A]
    (X : Type u) [AddCommGroup X] [Module A X] (Y : ModuleCat.{u} A)
    {n : ℕ} (hX : Subsingleton (Ext (ModuleCat.of A X) Y n)) :
    ∀ (m : ℕ), Subsingleton (Ext (ModuleCat.of A (Fin m → X)) Y n) := by
  intro m
  induction m with
  | zero =>
    have hzero : IsZero (ModuleCat.of A (Fin 0 → X)) := by
      rw [IsZero.iff_id_eq_zero]
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
      ext i; exact Fin.elim0 i
    refine ⟨fun a b ↦ ?_⟩
    have : ∀ c : Ext (ModuleCat.of A (Fin 0 → X)) Y n, c = 0 := fun c ↦ by
      rw [← Ext.mk₀_id_comp c, hzero.eq_of_src (𝟙 _) 0, Ext.mk₀_zero, Ext.zero_comp]
    rw [this a, this b]
  | succ m ih =>
    let f : ModuleCat.of A X ⟶ ModuleCat.of A (Fin (m + 1) → X) := ModuleCat.ofHom
      { toFun := fun x i ↦ Fin.cases x (fun _ ↦ 0) i
        map_add' := fun a b ↦ by ext i; cases i using Fin.cases <;> simp
        map_smul' := fun r a ↦ by ext i; cases i using Fin.cases <;> simp }
    let g : ModuleCat.of A (Fin (m + 1) → X) ⟶ ModuleCat.of A (Fin m → X) := ModuleCat.ofHom
      { toFun := fun v j ↦ v j.succ
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfg : f ≫ g = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; ext j; rfl
    let S : ShortComplex (ModuleCat.{u} A) := ShortComplex.mk f g hfg
    have hS : S.ShortExact := by
      refine shortExact_of_injective_surjective_exact S ?_ ?_ ?_
      · intro a b hab
        have := congrFun hab 0
        simpa [S, f] using this
      · intro w
        refine ⟨Fin.cases 0 w, ?_⟩
        ext j; rfl
      · intro v hv
        refine ⟨v 0, ?_⟩
        ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => exact (congrFun hv j).symm
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ c : Ext (ModuleCat.of A (Fin (m + 1) → X)) Y n, c = 0 := fun c ↦ by
      have hfc : (Ext.mk₀ S.f).comp c (zero_add n) = 0 := Subsingleton.elim _ _
      obtain ⟨d, hd⟩ := Ext.contravariant_sequence_exact₂ hS Y c hfc
      have hd0 : d = 0 := Subsingleton.elim d 0
      rw [← hd, hd0, Ext.comp_zero]
    rw [h0 a, h0 b]

/-- Helper forward map for `adjIndLeft`. -/
noncomputable def adjIndLeftToFun (R : Type u) [CommRing R]
    (S₁ : Type u) [Ring S₁] [Algebra R S₁]
    (S₂ : Type u) [Ring S₂] [Algebra R S₂]
    {X₁ : ModuleCat.{u} S₁} {Z : ModuleCat.{u} (S₁ ⊗[R] S₂)}
    (f : (BoxMod.rightFunctor R S₁ S₂ S₂).obj X₁ ⟶ Z) :
    X₁ ⟶ (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeftRingHom : S₁ →+* S₁ ⊗[R] S₂)).obj Z :=
  letI : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  letI : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  ModuleCat.homMk
    (AddCommGrpCat.ofHom
      { toFun := fun x₁ ↦ f.hom ⟨x₁ ⊗ₜ[R] (1 : S₂)⟩
        map_zero' := by
          change f.hom ⟨(0 : X₁) ⊗ₜ[R] (1 : S₂)⟩ = 0
          rw [TensorProduct.zero_tmul]; exact map_zero f.hom
        map_add' := fun a b ↦ by
          have : (⟨(a + b) ⊗ₜ[R] (1 : S₂)⟩ : BoxMod R S₁ S₂ X₁ S₂) =
            ⟨a ⊗ₜ[R] (1 : S₂)⟩ + ⟨b ⊗ₜ[R] (1 : S₂)⟩ :=
            BoxMod.ext (TensorProduct.add_tmul a b 1)
          exact (congrArg f.hom this).trans (map_add f.hom _ _) })
    fun s₁ ↦ by
      ext x₁
      let x₁' : X₁ := x₁
      have : (⟨(s₁ • x₁') ⊗ₜ[R] (1 : S₂)⟩ : BoxMod R S₁ S₂ X₁ S₂) =
        (s₁ ⊗ₜ[R] (1 : S₂)) • ⟨x₁' ⊗ₜ[R] (1 : S₂)⟩ := by
        rw [BoxMod.smul_tmul, one_smul]
      exact ((congrArg f.hom this).trans (map_smul f.hom (s₁ ⊗ₜ[R] (1 : S₂)) _)).symm

/-- Helper inverse map for `adjIndLeft`. -/
noncomputable def adjIndLeftInvFun (R : Type u) [CommRing R]
    (S₁ : Type u) [Ring S₁] [Algebra R S₁]
    (S₂ : Type u) [Ring S₂] [Algebra R S₂]
    {X₁ : ModuleCat.{u} S₁} {Z : ModuleCat.{u} (S₁ ⊗[R] S₂)}
    (g : X₁ ⟶ (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeftRingHom : S₁ →+* S₁ ⊗[R] S₂)).obj Z) :
    (BoxMod.rightFunctor R S₁ S₂ S₂).obj X₁ ⟶ Z := by
  letI : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
  letI : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  letI : Module R Z := Module.compHom Z (algebraMap R (S₁ ⊗[R] S₂))
  let gFun : X₁ → Z := fun x₁ ↦ g.hom x₁
  have hgAdd : ∀ a b : X₁, gFun (a + b) = gFun a + gFun b := fun a b ↦ map_add g.hom a b
  have hgSmul : ∀ (s₁ : S₁) (a : X₁), gFun (s₁ • a) = (s₁ ⊗ₜ[R] (1 : S₂)) • gFun a :=
    fun s₁ a ↦ map_smul g.hom s₁ a
  let liftMap : X₁ ⊗[R] S₂ →ₗ[R] Z :=
    TensorProduct.lift
      { toFun := fun x₁ ↦
          { toFun := fun s₂ ↦ ((1 : S₁) ⊗ₜ[R] s₂) • gFun x₁
            map_add' := fun a b ↦ by rw [TensorProduct.tmul_add, add_smul]
            map_smul' := fun r a ↦ by
              change ((1 : S₁) ⊗ₜ[R] (r • a)) • gFun x₁ =
                algebraMap R (S₁ ⊗[R] S₂) r • (((1 : S₁) ⊗ₜ[R] a) • gFun x₁)
              rw [TensorProduct.tmul_smul, Algebra.smul_def, mul_smul] }
        map_add' := fun a b ↦ by
          apply LinearMap.ext; intro s₂
          change ((1 : S₁) ⊗ₜ[R] s₂) • gFun (a + b) =
            ((1 : S₁) ⊗ₜ[R] s₂) • gFun a + ((1 : S₁) ⊗ₜ[R] s₂) • gFun b
          rw [hgAdd, smul_add]
        map_smul' := fun r a ↦ by
          apply LinearMap.ext; intro s₂
          change ((1 : S₁) ⊗ₜ[R] s₂) • gFun (algebraMap R S₁ r • a) =
            algebraMap R (S₁ ⊗[R] S₂) r • (((1 : S₁) ⊗ₜ[R] s₂) • gFun a)
          rw [hgSmul (algebraMap R S₁ r) a, ← mul_smul, ← mul_smul,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
            Algebra.TensorProduct.algebraMap_apply,
            Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] }
  exact ModuleCat.ofHom
    { toFun := fun z ↦ liftMap z.val
      map_add' := fun z₁ z₂ ↦ map_add liftMap z₁.val z₂.val
      map_smul' := fun a z ↦ by
        induction a using TensorProduct.inductionOn with
        | add a₁ a₂ h₁ h₂ =>
          change liftMap ((a₁ + a₂) • z).val = (a₁ + a₂) • liftMap z.val
          rw [add_smul, add_smul]
          exact (map_add liftMap _ _).trans (congrArg₂ (· + ·) h₁ h₂)
        | tmul s₁ s₂ =>
          rcases z with ⟨v⟩
          induction v using TensorProduct.inductionOn with
          | add v₁ v₂ h₁ h₂ =>
            have hv : ((s₁ ⊗ₜ[R] s₂) • (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ X₁ S₂)).val =
                ((s₁ ⊗ₜ[R] s₂) • (⟨v₁⟩ : BoxMod R S₁ S₂ X₁ S₂)).val +
                ((s₁ ⊗ₜ[R] s₂) • (⟨v₂⟩ : BoxMod R S₁ S₂ X₁ S₂)).val := by
              change ((s₁ ⊗ₜ[R] s₂) • (⟨v₁⟩ + ⟨v₂⟩ : BoxMod R S₁ S₂ X₁ S₂)).val = _
              rw [smul_add]; rfl
            change liftMap _ = (s₁ ⊗ₜ[R] s₂) • liftMap (v₁ + v₂)
            rw [hv, map_add, map_add, smul_add, h₁, h₂]; rfl
          | tmul x₁ t₂ =>
            change ((1 : S₁) ⊗ₜ[R] (s₂ * t₂)) • gFun (s₁ • x₁) =
              (s₁ ⊗ₜ[R] s₂) • (((1 : S₁) ⊗ₜ[R] t₂) • gFun x₁)
            rw [hgSmul s₁ x₁, ← mul_smul, ← mul_smul,
              Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one] }

/-- Exact adjunction `BoxMod.rightFunctor R S₁ S₂ S₂ ⊣ restrictScalars includeLeft`. -/
noncomputable def adjIndLeft (R : Type u) [CommRing R]
    (S₁ : Type u) [Ring S₁] [Algebra R S₁]
    (S₂ : Type u) [Ring S₂] [Algebra R S₂] :
    BoxMod.rightFunctor R S₁ S₂ S₂ ⊣
      ModuleCat.restrictScalars (Algebra.TensorProduct.includeLeftRingHom : S₁ →+* S₁ ⊗[R] S₂) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X₁ Z ↦
        letI : Module R X₁ := Module.compHom X₁ (algebraMap R S₁)
        letI : IsScalarTower R S₁ X₁ := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
        { toFun := fun f ↦ adjIndLeftToFun R S₁ S₂ f
          invFun := fun g ↦ adjIndLeftInvFun R S₁ S₂ g
          left_inv := fun f ↦ by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨v⟩
            induction v using TensorProduct.inductionOn with
            | add v₁ v₂ h₁ h₂ =>
              let L := (adjIndLeftInvFun R S₁ S₂ (adjIndLeftToFun R S₁ S₂ f)).hom
              exact (map_add L ⟨v₁⟩ ⟨v₂⟩).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add f.hom ⟨v₁⟩ ⟨v₂⟩).symm)
            | tmul x₁ s₂ =>
              change ((1 : S₁) ⊗ₜ[R] s₂) • f.hom ⟨x₁ ⊗ₜ[R] (1 : S₂)⟩ = f.hom ⟨x₁ ⊗ₜ[R] s₂⟩
              have hact : ((1 : S₁) ⊗ₜ[R] s₂) • (⟨x₁ ⊗ₜ[R] (1 : S₂)⟩ : BoxMod R S₁ S₂ X₁ S₂) =
                  ⟨x₁ ⊗ₜ[R] s₂⟩ :=
                (BoxMod.smul_tmul (1 : S₁) s₂ x₁ (1 : S₂)).trans
                  (BoxMod.ext (by rw [one_smul, smul_eq_mul, mul_one]))
              exact (map_smul f.hom ((1 : S₁) ⊗ₜ[R] s₂) ⟨x₁ ⊗ₜ[R] (1 : S₂)⟩).symm.trans
                (congrArg f.hom hact)
          right_inv := fun g ↦ by
            apply ModuleCat.hom_ext; apply LinearMap.ext; intro x₁
            change ((1 : S₁) ⊗ₜ[R] (1 : S₂)) • g.hom x₁ = g.hom x₁
            rw [← Algebra.TensorProduct.one_def, one_smul] }
      homEquiv_naturality_left_symm := fun {X' X Y} f g ↦ by
        let : Module R X' := Module.compHom X' (algebraMap R S₁)
        let : IsScalarTower R S₁ X' := ⟨fun r s x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨v⟩
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          let L := (adjIndLeftInvFun R S₁ S₂ (f ≫ g)).hom
          let R' := ((BoxMod.rightFunctor R S₁ S₂ S₂).map f ≫ adjIndLeftInvFun R S₁ S₂ g).hom
          exact (map_add L ⟨v₁⟩ ⟨v₂⟩).trans ((congrArg₂ (· + ·) h₁ h₂).trans (map_add R' ⟨v₁⟩ ⟨v₂⟩).symm)
        | tmul x₁ s₂ => rfl
      homEquiv_naturality_right := fun _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl) }

/-- Helper identifying `BoxMod R S₁ S₂ X₁ X₂` (for any compatible `Module R X₁`) with
`(BoxMod.rightFunctor R S₁ S₂ X₂).obj (ModuleCat.of S₁ X₁)`. -/
noncomputable def boxModRightFunctorIso (R : Type u) [CommRing R]
    (S₁ : Type u) [Ring S₁] [Algebra R S₁]
    (S₂ : Type u) [Ring S₂] [Algebra R S₂]
    (X₁ : Type u) [AddCommGroup X₁] [Module S₁ X₁]
    (m₁ : Module R X₁) (st₁ : @IsScalarTower R S₁ X₁ _ _ m₁.toSMul)
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂] :
    ModuleCat.of (S₁ ⊗[R] S₂) (@BoxMod R _ S₁ _ _ S₂ _ _ X₁ _ m₁ _ st₁ X₂ _ _ _ _) ≅
      (BoxMod.rightFunctor R S₁ S₂ X₂).obj (ModuleCat.of S₁ X₁) := by
  have hm : m₁ = Module.compHom X₁ (algebraMap R S₁) := by
    let _ := m₁; let _ := st₁
    ext r x
    change r • x = (algebraMap R S₁ r) • x
    rw [← smul_one_smul S₁ r x, Algebra.algebraMap_eq_smul_one]
  subst hm
  exact Iso.refl _

/-- **Fact K2 (left)**: If `X₁` has infinite grade over `S₁`, `S₂` and `Y₂` are finite free over `R`,
and `X₂` is finite projective over `R`, then `Ext^n_{S₁ ⊗ S₂}(X₁ ⊠ X₂, S₁ ⊠ Y₂) = 0` for all `n`. -/
theorem ext_box_zero_of_infiniteGrade_left (R : Type u) [CommRing R]
    (S₁ : Type u) [Ring S₁] [Algebra R S₁]
    (S₂ : Type u) [Ring S₂] [Algebra R S₂] [Module.Free R S₂] [Module.Finite R S₂]
    (X₁ : Type u) [AddCommGroup X₁] [Module R X₁] [Module S₁ X₁] [IsScalarTower R S₁ X₁]
    (hX₁ : InfiniteGrade S₁ (ModuleCat.of S₁ X₁))
    (Y₂ : Type u) [AddCommGroup Y₂] [Module R Y₂] [Module S₂ Y₂] [IsScalarTower R S₂ Y₂]
    [Module.Free R Y₂] [Module.Finite R Y₂] :
    ∀ (n : ℕ) (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂]
      [IsScalarTower R S₂ X₂] [Module.Projective R X₂] [Module.Finite R X₂],
      Subsingleton (Ext (ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂))
        (ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ S₁ Y₂)) n) := by
  let Z : ModuleCat.{u} (S₁ ⊗[R] S₂) := ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ S₁ Y₂)
  -- First prove the free case `X₂ = S₂` for all `n`.
  have hS₂ : ∀ k : ℕ,
      Subsingleton (Ext (ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ S₂)) Z k) := fun k ↦ by
    have hR : ∀ (r : R) (x : X₁),
        @HSMul.hSMul R X₁ X₁ _ r x = (algebraMap R S₁ r) • x := fun r x ↦ by
      rw [← smul_one_smul S₁ r x, Algebra.algebraMap_eq_smul_one]
    -- Identify `restrictScalars includeLeft Z` with `ι → S₁`.
    let bY := Module.Free.chooseBasis R Y₂
    let ι := Module.Free.ChooseBasisIndex R Y₂
    let eZ : (ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeLeftRingHom : S₁ →+* S₁ ⊗[R] S₂)).obj Z ≅
        ModuleCat.of S₁ (ι → S₁) := by
      let eR : BoxMod R S₁ S₂ S₁ Y₂ ≃ₗ[R] (ι → S₁) :=
        BoxMod.valLinearEquiv.trans
          ((TensorProduct.congr (LinearEquiv.refl R S₁) bY.equivFun).trans
            (TensorProduct.piScalarRight R R S₁ ι))
      have hsmul : ∀ (s₁ : S₁) (z : BoxMod R S₁ S₂ S₁ Y₂),
          eR ((s₁ ⊗ₜ[R] (1 : S₂)) • z) = s₁ • eR z := by
        intro s₁ ⟨v⟩
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          have hv : ((s₁ ⊗ₜ[R] (1 : S₂)) • (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ S₁ Y₂)) =
              (s₁ ⊗ₜ[R] (1 : S₂)) • ⟨v₁⟩ + (s₁ ⊗ₜ[R] (1 : S₂)) • ⟨v₂⟩ := by
            change (s₁ ⊗ₜ[R] (1 : S₂)) • (⟨v₁⟩ + ⟨v₂⟩ : BoxMod R S₁ S₂ S₁ Y₂) = _
            rw [smul_add]
          rw [hv, map_add, h₁, h₂, ← smul_add, ← map_add]; rfl
        | tmul a y =>
          ext i
          simp only [BoxMod.smul_tmul, one_smul, Pi.smul_apply, smul_eq_mul]
          change bY.equivFun y i • (s₁ * a) = s₁ * (bY.equivFun y i • a)
          rw [mul_smul_comm]
      exact ModuleCat.isoMk
        (AddEquiv.toAddCommGrpIso eR.toAddEquiv)
        fun s₁ ↦ by
          ext z
          let z' : BoxMod R S₁ S₂ S₁ Y₂ := z
          exact (hsmul s₁ z').symm
    have hExtZ : Subsingleton (Ext (ModuleCat.of S₁ X₁)
        ((ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeLeftRingHom : S₁ →+* S₁ ⊗[R] S₂)).obj Z) k) := by
      have := ext_subsingleton_fintype_pi_right (ModuleCat.of S₁ X₁) S₁ ι (hX₁ k)
      refine ⟨fun a b ↦ ?_⟩
      have h1 : a.comp (Ext.mk₀ eZ.hom) (add_zero k) = b.comp (Ext.mk₀ eZ.hom) (add_zero k) :=
        Subsingleton.elim _ _
      have h2 := congrArg (fun w ↦ w.comp (Ext.mk₀ eZ.inv) (add_zero k)) h1
      simpa [Ext.comp_assoc _ _ _ _ (add_zero 0) (add_zero k),
        Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id] using h2
    have hAdj : Subsingleton (Ext ((BoxMod.rightFunctor R S₁ S₂ S₂).obj (ModuleCat.of S₁ X₁)) Z k) :=
      ((adjIndLeft R S₁ S₂).extEquiv
        (X := ModuleCat.of S₁ X₁) (Y := Z) (n := k)).toEquiv.subsingleton
    -- Identify `BoxMod R S₁ S₂ X₁ S₂` (with given `Module R X₁`) and
    -- `(BoxMod.rightFunctor R S₁ S₂ S₂).obj (ModuleCat.of S₁ X₁)` (with `compHom` `Module R X₁`).
    let isoMod : ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ S₂) ≅
        (BoxMod.rightFunctor R S₁ S₂ S₂).obj (ModuleCat.of S₁ X₁) :=
      boxModRightFunctorIso R S₁ S₂ X₁ inferInstance inferInstance S₂
    refine ⟨fun a b ↦ ?_⟩
    have h1 : (Ext.mk₀ isoMod.inv).comp a (zero_add k) = (Ext.mk₀ isoMod.inv).comp b (zero_add k) :=
      hAdj.elim _ _
    have h2 := congrArg (fun w ↦ (Ext.mk₀ isoMod.hom).comp w (zero_add k)) h1
    simpa [← Ext.comp_assoc _ _ _ (zero_add 0) _ (zero_add k),
      Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp] using h2
  -- Hence also for `X₂ = Fin m → S₂` for all `m, k`.
  have hFreeFin : ∀ (m k : ℕ),
      Subsingleton (Ext (ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ (Fin m → S₂))) Z k) := by
    intro m k
    have := ext_subsingleton_pi_left (BoxMod R S₁ S₂ X₁ S₂) Z (hS₂ k) m
    let fwd : BoxMod R S₁ S₂ X₁ (Fin m → S₂) →ₗ[S₁ ⊗[R] S₂] (Fin m → BoxMod R S₁ S₂ X₁ S₂) :=
      { toFun := fun z i ↦ BoxMod.map LinearMap.id (LinearMap.proj (R := S₂) i) z
        map_add' := fun a b ↦ by ext i; exact congrArg BoxMod.val (map_add _ a b)
        map_smul' := fun a z ↦ by
          ext i; exact congrArg BoxMod.val (map_smul _ a z) }
    let bwd : (Fin m → BoxMod R S₁ S₂ X₁ S₂) →ₗ[S₁ ⊗[R] S₂] BoxMod R S₁ S₂ X₁ (Fin m → S₂) :=
      { toFun := fun f ↦ ∑ i : Fin m,
          BoxMod.map LinearMap.id (LinearMap.single S₂ (fun _ : Fin m ↦ S₂) i) (f i)
        map_add' := fun a b ↦ by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun a f ↦ by simp [Finset.smul_sum, map_smul] }
    have hlr : ∀ z, bwd (fwd z) = z := fun ⟨v⟩ ↦ by
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ =>
        have hv : (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ X₁ (Fin m → S₂)) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
        rw [hv, map_add, map_add, h₁, h₂]
      | tmul x₁ g =>
        apply BoxMod.ext
        change (∑ i : Fin m, BoxMod.map (R := R) (S₁ := S₁) (S₂ := S₂) (X₁ := X₁)
            LinearMap.id (LinearMap.single S₂ (fun _ : Fin m ↦ S₂) i)
            ⟨x₁ ⊗ₜ[R] g i⟩).val = x₁ ⊗ₜ[R] g
        have hsum : ∀ (s : Finset (Fin m)) (f : Fin m → BoxMod R S₁ S₂ X₁ (Fin m → S₂)),
            (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := fun s f ↦ map_sum BoxMod.valLinearEquiv f s
        rw [hsum]
        change (∑ i : Fin m, x₁ ⊗ₜ[R] (Pi.single i (g i) : Fin m → S₂)) = x₁ ⊗ₜ[R] g
        rw [← TensorProduct.tmul_sum]
        congr 1; ext j
        simp [Finset.sum_apply, Pi.single_apply]
    have hrl : ∀ f, fwd (bwd f) = f := fun f ↦ by
      ext j
      change (BoxMod.map LinearMap.id (LinearMap.proj (R := S₂) j)
        (∑ i : Fin m, BoxMod.map LinearMap.id
          (LinearMap.single S₂ (fun _ : Fin m ↦ S₂) i) (f i))).val = (f j).val
      rw [map_sum]
      have hterm : ∀ (i : Fin m) (z : BoxMod R S₁ S₂ X₁ S₂),
          BoxMod.map (R := R) (S₁ := S₁) (S₂ := S₂) (X₁ := X₁)
            LinearMap.id (LinearMap.proj (R := S₂) j)
            (BoxMod.map LinearMap.id (LinearMap.single S₂ (fun _ : Fin m ↦ S₂) i) z) =
          if i = j then z else 0 := fun i z ↦ by
        rcases z with ⟨v⟩
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          have hv : (⟨v₁ + v₂⟩ : BoxMod R S₁ S₂ X₁ S₂) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
          rw [hv, map_add, map_add, h₁, h₂]
          split_ifs <;> simp
        | tmul x₁ s₂ =>
          split_ifs with hij
          · subst hij
            apply BoxMod.ext
            change x₁ ⊗ₜ[R] ((Pi.single i s₂ : Fin m → S₂) i) = x₁ ⊗ₜ[R] s₂
            rw [Pi.single_eq_same]
          · apply BoxMod.ext
            change x₁ ⊗ₜ[R] ((Pi.single i s₂ : Fin m → S₂) j) = 0
            rw [Pi.single_eq_of_ne (Ne.symm hij), TensorProduct.tmul_zero]
      have hsum : (∑ i : Fin m, BoxMod.map (R := R) (S₁ := S₁) (S₂ := S₂) (X₁ := X₁)
          LinearMap.id (LinearMap.proj (R := S₂) j)
          (BoxMod.map LinearMap.id (LinearMap.single S₂ (fun _ : Fin m ↦ S₂) i) (f i))) =
        f j := by
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i (f i)]
        simp
      exact congrArg BoxMod.val hsum
    let iso := LinearEquiv.toModuleIso (LinearEquiv.ofLinearMap fwd bwd
      (LinearMap.ext hrl) (LinearMap.ext hlr))
    refine ⟨fun a b ↦ ?_⟩
    have h1 : (Ext.mk₀ iso.inv).comp a (zero_add k) = (Ext.mk₀ iso.inv).comp b (zero_add k) :=
      Subsingleton.elim _ _
    have h2 := congrArg (fun w ↦ (Ext.mk₀ iso.hom).comp w (zero_add k)) h1
    simpa [← Ext.comp_assoc _ _ _ (zero_add 0) _ (zero_add k),
      Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp] using h2
  -- Now induct on `n` for arbitrary finite `R`-projective `S₂`-modules `X₂`.
  intro n
  induction n with
  | zero =>
    intro X₂ _ _ _ _ _ _
    -- Pick a surjection `π : (Fin m → S₂) →ₗ[S₂] X₂` from a finite `R`-generating set of `X₂`.
    obtain ⟨s, hs⟩ := ‹Module.Finite R X₂›.fg_top
    let eFin := s.equivFin
    let m := s.card
    let gen : Fin m → X₂ := fun i ↦ (eFin.symm i).1
    let π : (Fin m → S₂) →ₗ[S₂] X₂ :=
      { toFun := fun f ↦ ∑ i : Fin m, f i • gen i
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by simp [Finset.smul_sum, mul_smul] }
    have hπ : Function.Surjective π := by
      intro x
      have hx : x ∈ Submodule.span R (s : Set X₂) := by rw [hs]; trivial
      refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, by simp⟩
        (fun a b _ _ ⟨fa, hfa⟩ ⟨fb, hfb⟩ ↦ ⟨fa + fb, by rw [map_add, hfa, hfb]⟩)
        (fun r a _ ⟨fa, hfa⟩ ↦ ⟨algebraMap R S₂ r • fa, by
          rw [map_smul, hfa, algebraMap_smul]⟩) hx
      refine ⟨Pi.single (eFin ⟨y, hy⟩) 1, ?_⟩
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (eFin ⟨y, hy⟩)]
      · simp [gen]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    -- `BoxMod.map id π` is surjective.
    let πBox : ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ (Fin m → S₂)) ⟶
        ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂) :=
      ModuleCat.ofHom (BoxMod.map LinearMap.id π)
    have hπBox : Function.Surjective πBox.hom := by
      intro ⟨v⟩
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ =>
        rcases h₁ with ⟨z₁, hz₁⟩
        rcases h₂ with ⟨z₂, hz₂⟩
        exact ⟨z₁ + z₂, (map_add _ z₁ z₂).trans (BoxMod.ext (by
          change (πBox.hom z₁).val + (πBox.hom z₂).val = v₁ + v₂
          rw [congrArg BoxMod.val hz₁, congrArg BoxMod.val hz₂]))⟩
      | tmul x₁ x₂ =>
        obtain ⟨f, rfl⟩ := hπ x₂
        exact ⟨⟨x₁ ⊗ₜ[R] f⟩, rfl⟩
    have := hFreeFin m 0
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ c : Ext (ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂)) Z 0, c = 0 := fun c ↦ by
      obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 c
      have hcomp : Ext.mk₀ (πBox ≫ φ) = 0 := by
        rw [← Ext.mk₀_comp_mk₀]; exact Subsingleton.elim _ _
      have hzero : πBox ≫ φ = 0 := (Ext.mk₀_bijective _ _).1 (by rw [hcomp, Ext.mk₀_zero])
      have hφ : φ = 0 := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
        obtain ⟨z, rfl⟩ := hπBox y
        exact congrArg (fun ψ : _ ⟶ Z ↦ ψ.hom z) hzero
      rw [hφ, Ext.mk₀_zero]
    rw [h0 a, h0 b]
  | succ n ih =>
    intro X₂ _ _ _ _ _ _
    obtain ⟨s, hs⟩ := ‹Module.Finite R X₂›.fg_top
    let eFin := s.equivFin
    let m := s.card
    let gen : Fin m → X₂ := fun i ↦ (eFin.symm i).1
    let π : (Fin m → S₂) →ₗ[S₂] X₂ :=
      { toFun := fun f ↦ ∑ i : Fin m, f i • gen i
        map_add' := fun a b ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c a ↦ by simp [Finset.smul_sum, mul_smul] }
    have hπ : Function.Surjective π := by
      intro x
      have hx : x ∈ Submodule.span R (s : Set X₂) := by rw [hs]; trivial
      refine Submodule.span_induction (fun y hy ↦ ?_) ⟨0, by simp⟩
        (fun a b _ _ ⟨fa, hfa⟩ ⟨fb, hfb⟩ ↦ ⟨fa + fb, by rw [map_add, hfa, hfb]⟩)
        (fun r a _ ⟨fa, hfa⟩ ↦ ⟨algebraMap R S₂ r • fa, by
          rw [map_smul, hfa, algebraMap_smul]⟩) hx
      refine ⟨Pi.single (eFin ⟨y, hy⟩) 1, ?_⟩
      simp only [π, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (eFin ⟨y, hy⟩)]
      · simp [gen]
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · intro hi; exact absurd (Finset.mem_univ _) hi
    -- `π` splits over `R` since `X₂` is projective over `R`.
    obtain ⟨sec, hsec⟩ := Module.projective_lifting_property (π.restrictScalars R) LinearMap.id hπ
    let K := LinearMap.ker π
    -- `K` is an `R`-direct summand of `Fin m → S₂`, hence finite and projective over `R`.
    let rProj : (Fin m → S₂) →ₗ[R] K :=
      { toFun := fun p ↦ ⟨p - sec (π p), by
          change π (p - sec (π p)) = 0
          rw [map_sub]
          have : π (sec (π p)) = π p := congrArg (fun l : X₂ →ₗ[R] X₂ ↦ l (π p)) hsec
          rw [this, sub_self]⟩
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add]; abel)
        map_smul' := fun r a ↦ Subtype.ext (by
          change r • a - sec (π (r • a)) = r • (a - sec (π a))
          have h1 : π (r • a) = r • π a := map_smul (π.restrictScalars R) r a
          rw [h1, map_smul, smul_sub]) }
    have hrProj_sec : rProj.comp ((K.subtype).restrictScalars R) = LinearMap.id := by
      apply LinearMap.ext; intro ⟨k, hk⟩
      apply Subtype.ext
      change k - sec (π k) = k
      rw [show π k = 0 from hk, map_zero, sub_zero]
    have : Module.Finite R K := Module.Finite.of_surjective rProj fun k ↦
      ⟨k.1, congrArg (fun l : K →ₗ[R] K ↦ l k) hrProj_sec⟩
    have : Module.Projective R K :=
      Module.Projective.of_split ((K.subtype).restrictScalars R) rProj hrProj_sec
    -- Split short exact sequence `0 → BoxMod X₁ K → BoxMod X₁ (Fin m → S₂) → BoxMod X₁ X₂ → 0`.
    let ιBox : ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ K) ⟶
        ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ (Fin m → S₂)) :=
      ModuleCat.ofHom (BoxMod.map LinearMap.id K.subtype)
    let πBox : ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ (Fin m → S₂)) ⟶
        ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂) :=
      ModuleCat.ofHom (BoxMod.map LinearMap.id π)
    have hcomp : ιBox ≫ πBox = 0 := by
      apply ModuleCat.hom_ext; apply LinearMap.ext; intro ⟨v⟩
      apply BoxMod.ext
      induction v using TensorProduct.inductionOn with
      | add v₁ v₂ h₁ h₂ =>
        change (TensorProduct.map _ _) ((TensorProduct.map _ _) (v₁ + v₂)) = 0
        rw [map_add, map_add]
        exact (congrArg₂ (· + ·) h₁ h₂).trans (add_zero 0)
      | tmul x₁ k =>
        change x₁ ⊗ₜ[R] (π k.1) = 0
        rw [show π k.1 = 0 from k.2, TensorProduct.tmul_zero]
    let S : ShortComplex (ModuleCat.{u} (S₁ ⊗[R] S₂)) := ShortComplex.mk ιBox πBox hcomp
    have hS : S.ShortExact := by
      refine shortExact_of_injective_surjective_exact S ?_ ?_ ?_
      · -- Injectivity via `rProj.lTensor X₁` retraction.
        intro ⟨v₁⟩ ⟨v₂⟩ h
        have hval := congrArg (fun z : BoxMod R S₁ S₂ X₁ (Fin m → S₂) ↦ rProj.lTensor X₁ z.val) h
        have hret : ∀ w : X₁ ⊗[R] K,
            rProj.lTensor X₁ (TensorProduct.map LinearMap.id ((K.subtype).restrictScalars R) w) = w := by
          intro w
          induction w using TensorProduct.inductionOn with
          | add w₁ w₂ h₁ h₂ =>
            rw [map_add, map_add, h₁, h₂]
          | tmul x₁ k =>
            change x₁ ⊗ₜ[R] (rProj k.1) = x₁ ⊗ₜ[R] k
            congr 1; exact congrArg (fun l : K →ₗ[R] K ↦ l k) hrProj_sec
        exact BoxMod.ext (by rw [← hret v₁, ← hret v₂]; exact hval)
      · -- Surjectivity via `sec.lTensor X₁` section.
        intro y
        rcases y with ⟨v⟩
        refine ⟨⟨sec.lTensor X₁ v⟩, BoxMod.ext ?_⟩
        induction v using TensorProduct.inductionOn with
        | add v₁ v₂ h₁ h₂ =>
          change (TensorProduct.map _ _) (sec.lTensor X₁ (v₁ + v₂)) = v₁ + v₂
          rw [map_add, map_add]
          exact congrArg₂ (· + ·) h₁ h₂
        | tmul x₁ x₂ =>
          change x₁ ⊗ₜ[R] (π (sec x₂)) = x₁ ⊗ₜ[R] x₂
          congr 1; exact congrArg (fun l : X₂ →ₗ[R] X₂ ↦ l x₂) hsec
      · -- Exactness at the middle via `p = ι(rProj p) + sec(π p)`.
        intro y hv
        rcases y with ⟨v⟩
        have hv' : (π.restrictScalars R).lTensor X₁ v = 0 := by
          have := congrArg BoxMod.val hv
          exact this
        refine ⟨⟨rProj.lTensor X₁ v⟩, BoxMod.ext ?_⟩
        have hdecomp : ∀ w : X₁ ⊗[R] (Fin m → S₂),
            TensorProduct.map LinearMap.id ((K.subtype).restrictScalars R) (rProj.lTensor X₁ w) +
            sec.lTensor X₁ ((π.restrictScalars R).lTensor X₁ w) = w := by
          intro w
          induction w using TensorProduct.inductionOn with
          | add w₁ w₂ h₁ h₂ =>
            rw [map_add, map_add, map_add, map_add]
            calc _ = (TensorProduct.map LinearMap.id ((K.subtype).restrictScalars R)
                        (rProj.lTensor X₁ w₁) +
                      sec.lTensor X₁ ((π.restrictScalars R).lTensor X₁ w₁)) +
                     (TensorProduct.map LinearMap.id ((K.subtype).restrictScalars R)
                        (rProj.lTensor X₁ w₂) +
                      sec.lTensor X₁ ((π.restrictScalars R).lTensor X₁ w₂)) := by abel
              _ = w₁ + w₂ := by rw [h₁, h₂]
          | tmul x₁ p =>
            change x₁ ⊗ₜ[R] (p - sec (π p)) + x₁ ⊗ₜ[R] (sec (π p)) = x₁ ⊗ₜ[R] p
            rw [← TensorProduct.tmul_add, sub_add_cancel]
        have := hdecomp v
        rw [hv', map_zero, add_zero] at this
        exact this
    -- Apply contravariant Ext LES: `Ext^n(K, Z) → Ext^{n+1}(X₂, Z) → Ext^{n+1}(P, Z)`.
    have := ih K
    have := hFreeFin m (n + 1)
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ c : Ext (ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂)) Z (n + 1),
        c = 0 := fun c ↦ by
      have hgc : (Ext.mk₀ S.g).comp c (zero_add (n + 1)) = 0 := Subsingleton.elim _ _
      obtain ⟨d, hd⟩ := Ext.contravariant_sequence_exact₃ hS Z c hgc (n₀ := n) (by lia)
      have hd0 : d = 0 := Subsingleton.elim d 0
      rw [← hd, hd0, Ext.comp_zero]
    rw [h0 a, h0 b]

/-- **Fact K2 (right)**: Symmetric version with infinite grade in the second tensor factor. -/
theorem ext_box_zero_of_infiniteGrade_right (R : Type u) [CommRing R]
    (S₁ : Type u) [Ring S₁] [Algebra R S₁] [Module.Free R S₁] [Module.Finite R S₁]
    (S₂ : Type u) [Ring S₂] [Algebra R S₂]
    (X₁ : Type u) [AddCommGroup X₁] [Module R X₁] [Module S₁ X₁] [IsScalarTower R S₁ X₁]
    [Module.Projective R X₁] [Module.Finite R X₁]
    (X₂ : Type u) [AddCommGroup X₂] [Module R X₂] [Module S₂ X₂] [IsScalarTower R S₂ X₂]
    (hX₂ : InfiniteGrade S₂ (ModuleCat.of S₂ X₂))
    (Y₁ : Type u) [AddCommGroup Y₁] [Module R Y₁] [Module S₁ Y₁] [IsScalarTower R S₁ Y₁]
    [Module.Free R Y₁] [Module.Finite R Y₁] (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂))
      (ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ Y₁ S₂)) n) := by
  have := ext_box_zero_of_infiniteGrade_left R S₂ S₁ X₂ hX₂ Y₁ n X₁
  let eAlg : (S₁ ⊗[R] S₂) ≃+* (S₂ ⊗[R] S₁) := (Algebra.TensorProduct.comm R S₁ S₂).toRingEquiv
  let F := ModuleCat.restrictScalars eAlg.toRingHom
  let G := ModuleCat.restrictScalars eAlg.symm.toRingHom
  let hFG : eAlg.toRingHom.comp eAlg.symm.toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ eAlg.apply_symm_apply x
  let hGF : eAlg.symm.toRingHom.comp eAlg.toRingHom = RingHom.id _ :=
    RingHom.ext fun x ↦ eAlg.symm_apply_apply x
  let eCat : ModuleCat.{u} (S₂ ⊗[R] S₁) ≌ ModuleCat.{u} (S₁ ⊗[R] S₂) :=
    CategoryTheory.Equivalence.mk F G
      ((ModuleCat.restrictScalarsId' (RingHom.id _) rfl).symm ≪≫
        ModuleCat.restrictScalarsComp' eAlg.symm.toRingHom eAlg.toRingHom
          (RingHom.id _) hFG.symm)
      ((ModuleCat.restrictScalarsComp' eAlg.toRingHom eAlg.symm.toRingHom
          (RingHom.id _) hGF.symm).symm ≪≫
        ModuleCat.restrictScalarsId' (RingHom.id _) rfl)
  let adj : eCat.functor ⊣ eCat.inverse := eCat.toAdjunction
  have : eCat.functor.Additive := inferInstanceAs F.Additive
  have : eCat.inverse.Additive := inferInstanceAs G.Additive
  have : PreservesFiniteLimits eCat.functor := inferInstanceAs (PreservesFiniteLimits F)
  have : PreservesFiniteColimits eCat.functor := inferInstanceAs (PreservesFiniteColimits F)
  have : PreservesFiniteLimits eCat.inverse := inferInstanceAs (PreservesFiniteLimits G)
  have : PreservesFiniteColimits eCat.inverse := inferInstanceAs (PreservesFiniteColimits G)
  let isoX : ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ X₁ X₂) ≅
      eCat.functor.obj (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ X₂ X₁)) :=
    ModuleCat.isoMk (AddEquiv.toAddCommGrpIso (BoxMod.swapEquiv).toAddEquiv)
      fun a ↦ by ext x; exact (BoxMod.swapEquiv_smul a x).symm
  let isoY : ModuleCat.of (S₁ ⊗[R] S₂) (BoxMod R S₁ S₂ Y₁ S₂) ≅
      eCat.functor.obj (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ S₂ Y₁)) :=
    ModuleCat.isoMk (AddEquiv.toAddCommGrpIso (BoxMod.swapEquiv).toAddEquiv)
      fun a ↦ by ext y; exact (BoxMod.swapEquiv_smul a y).symm
  -- Since `eCat` is an equivalence of abelian categories, `Ext (F U) (F V) n ≃+ Ext U V n`.
  let equivExt :
      Ext (eCat.functor.obj (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ X₂ X₁)))
          (eCat.functor.obj (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ S₂ Y₁))) n ≃+
      Ext (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ X₂ X₁))
          (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ S₂ Y₁)) n :=
    (adj.extEquiv (X := ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ X₂ X₁))
      (Y := eCat.functor.obj (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ S₂ Y₁)))).trans
      (by
        let isoGF := eCat.unitIso.symm.app
          (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ S₂ Y₁))
        exact
          { toFun := fun α ↦ α.comp (Ext.mk₀ isoGF.hom) (add_zero n)
            invFun := fun β ↦ β.comp (Ext.mk₀ isoGF.inv) (add_zero n)
            left_inv := fun α ↦ by
              dsimp only
              rw [Ext.comp_assoc _ _ _ _ (add_zero 0) (add_zero n),
                Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.comp_mk₀_id]
            right_inv := fun β ↦ by
              dsimp only
              rw [Ext.comp_assoc _ _ _ _ (add_zero 0) (add_zero n),
                Ext.mk₀_comp_mk₀, Iso.inv_hom_id, Ext.comp_mk₀_id]
            map_add' := fun _ _ ↦ Ext.add_comp _ _ _ (add_zero n) })
  have : Subsingleton (Ext (eCat.functor.obj (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ X₂ X₁)))
      (eCat.functor.obj (ModuleCat.of (S₂ ⊗[R] S₁) (BoxMod R S₂ S₁ S₂ Y₁))) n) :=
    equivExt.toEquiv.subsingleton
  refine ⟨fun a b ↦ ?_⟩
  have h1 : (Ext.mk₀ isoX.inv).comp (a.comp (Ext.mk₀ isoY.hom) (add_zero n)) (zero_add n) =
      (Ext.mk₀ isoX.inv).comp (b.comp (Ext.mk₀ isoY.hom) (add_zero n)) (zero_add n) :=
    Subsingleton.elim _ _
  have h2 := congrArg (fun w ↦
    ((Ext.mk₀ isoX.hom).comp w (zero_add n)).comp (Ext.mk₀ isoY.inv) (add_zero n)) h1
  simpa [← Ext.comp_assoc _ _ _ (zero_add 0) _ (zero_add n),
    Ext.comp_assoc _ _ _ _ (add_zero 0) (add_zero n),
    Ext.mk₀_comp_mk₀, Iso.hom_inv_id, Ext.mk₀_id_comp, Ext.comp_mk₀_id] using h2

end Vanishing

end IntegralARC
