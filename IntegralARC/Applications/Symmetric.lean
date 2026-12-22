/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Endomorphism.AugmentationDescent
public import IntegralARC.Applications.DominantDimension
public import IntegralARC.Applications.SymmetricTransfer
public import IntegralARC.Endomorphism.StableCharacter

/-! # Symmetric Tachikawa II and Tachikawa I counterexamples (Corollary B)


For a finite-free augmented `ℤ`-algebra `(Δ, ε)` whose integral augmentation
module has infinite grade and no positive self-Ext, this file constructs

1. The symmetric trivial extension `S = SymTrivExt Δ = Δ ⋉ Hom_ℤ(Δ, ℤ)` with augmentation
   `ε_S = ε ∘ proj`, showing `IsSymmetricIntAlgebra S`, infinite projective dimension and
   vanishing positive self-Ext of `AugMod ε_S R` over every nontrivial `R`, and simplicity over
   every field `k`.
2. The finite-free `ℤ`-algebra `Γ = EndOp S L_ℤ`, showing that over every field `k`, `Γ_k` is
   non-self-injective yet satisfies `Ext^{n+1}_{Γ_k}(D_k Γ_k, Γ_k) = 0` for all `n : ℕ`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Applications

open CategoryTheory CategoryTheory.Abelian MulOpposite
open scoped TensorProduct
open IntegralARC IntegralARC.BaseChange IntegralARC.Endomorphism

universe u v

/-! ## Tachikawa I over every field from a symmetric Tachikawa II algebra -/

section TachikawaOne

attribute [local instance] RingHomInvPair.of_ringEquiv in
/-- Infinite dominant dimension is invariant under ring isomorphisms. -/
lemma hasInfiniteDominantDimension_of_ringEquiv {R₁ R₂ : Type u} [Ring R₁] [Ring R₂] (e : R₁ ≃+* R₂)
    (h : HasInfiniteDominantDimension R₂) : HasInfiniteDominantDimension R₁ := by
  obtain ⟨I, η, d, hI, hη, h0, hd⟩ := h
  let J (n : ℕ) : ModuleCat.{u} R₁ := (ModuleCat.restrictScalars e.toRingHom).obj (I n)
  let eI (n : ℕ) : I n ≃ₛₗ[RingHomClass.toRingHom e.symm] J n :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        change r • x = e (e.symm r) • x
        rw [e.apply_symm_apply] }
  refine ⟨J, { toFun := fun x ↦ η (e x)
               map_add' := fun x y ↦ by rw [map_add, map_add]; rfl
               map_smul' := fun r x ↦ by rw [smul_eq_mul, map_mul, ← smul_eq_mul, map_smul]; rfl },
    fun n ↦ ((ModuleCat.restrictScalars e.toRingHom).map (ModuleCat.ofHom (d n))).hom, fun n ↦ ?_, hη.comp e.injective,
    fun x ↦ ?_, fun n ↦ hd n⟩
  · obtain ⟨h1, h2, h3⟩ := hI n
    exact ⟨Module.Finite.of_surjective (eI n).toLinearMap (eI n).surjective,
      Module.Projective.of_equiv (eI n), Module.Injective.of_ringEquiv e.symm (eI n)⟩
  · refine (h0 x).trans ⟨?_, ?_⟩
    · rintro ⟨y, hy⟩
      exact ⟨e.symm y, (congrArg η (e.apply_symm_apply y)).trans hy⟩
    · rintro ⟨y, hy⟩
      exact ⟨e y, hy⟩

/-- Transport `¬ Module.Injective` and `Ext^{n+1}(DualRegular k -, -) = 0` across a `k`-algebra
equivalence `e : R₁ ≃ₐ[k] R₂`. -/
lemma tachikawaOne_of_algEquiv {k : Type u} [Field k]
    {R₁ R₂ : Type u} [Ring R₁] [Algebra k R₁] [Ring R₂] [Algebra k R₂]
    (e : R₁ ≃ₐ[k] R₂)
    (hnp : ¬ Module.Injective R₂ R₂)
    (hext : ∀ n : ℕ, Subsingleton (Ext (ModuleCat.of R₂ (DualRegular k R₂))
      (ModuleCat.of R₂ R₂) (n + 1))) :
    ¬ Module.Injective R₁ R₁ ∧
      ∀ n : ℕ, Subsingleton (Ext (ModuleCat.of R₁ (DualRegular k R₁))
        (ModuleCat.of R₁ R₁) (n + 1)) := by
  refine ⟨fun h ↦ hnp (Module.Injective.of_ringEquiv e.toRingEquiv
    e.toRingEquiv.toSemilinearEquiv), fun n ↦ ?_⟩
  let t : DualRegular k R₁ ≃+ DualRegular k R₂ :=
    (LinearEquiv.dualMap e.symm.toLinearEquiv).toAddEquiv
  have ht : ∀ (a : R₁) (φ : DualRegular k R₁), t (a • φ) = e a • t φ := by
    intro a φ
    apply LinearMap.ext
    intro y
    change asForm φ (e.symm y * a) = asForm φ (e.symm (y * e a))
    rw [map_mul e.symm, e.symm_apply_apply]
  exact (ext_subsingleton_iff_of_ringEquiv e.toRingEquiv t ht e.toAddEquiv e.map_mul
    (n + 1)).mpr (hext n)

end TachikawaOne

/-! ## Corollary B -/

private lemma symTrivExt_selfExt_of {Δ : Type} [Ring Δ] [Module.Free ℤ Δ] [Module.Finite ℤ Δ]
    (ε : Δ →+* ℤ)
    (hGradeZ : InfiniteGrade Δ (ModuleCat.of Δ (AugModR ℤ Δ ε.toIntAlgHom)))
    (R : Type v) [CommRing R]
    (hΔ : ∀ n : ℕ, Subsingleton (Ext (ModuleCat.of (R ⊗[ℤ] Δ) (AugMod ε R))
      (ModuleCat.of (R ⊗[ℤ] Δ) (AugMod ε R)) (n + 1)))
    (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of (R ⊗[ℤ] SymTrivExt Δ) (AugMod (ε.comp SymTrivExt.proj) R))
      (ModuleCat.of (R ⊗[ℤ] SymTrivExt Δ) (AugMod (ε.comp SymTrivExt.proj) R)) (n + 1)) := by
  let S := SymTrivExt Δ
  let εS : S →+* ℤ := ε.comp SymTrivExt.proj
  let projR : BaseAlg R S →+* BaseAlg R Δ := TildeMod.quotient R
  have hiff := symTrivExt_ext_succ_iff ε hGradeZ R (ModuleCat.of (BaseAlg R Δ) (AugMod ε R)) n
  have h1 := hiff.mpr (hΔ n)
  let isoAug : (ModuleCat.restrictScalars projR).obj (ModuleCat.of (BaseAlg R Δ) (AugMod ε R)) ≅
      ModuleCat.of (BaseAlg R S) (AugMod εS R) :=
    ModuleCat.isoMk (AddEquiv.toAddCommGrpIso (AddEquiv.refl R)) fun a ↦ by
      ext r; let r' : R := r
      change (baseChangeAug εS R a) * r' = (baseChangeAug ε R (projR a)) * r'
      congr 1
      induction a using TensorProduct.inductionOn with
      | tmul c s =>
        change baseChangeAug εS R (c ⊗ₜ[ℤ] s) = baseChangeAug ε R (c ⊗ₜ[ℤ] s.a)
        rw [baseChangeAug_tmul, baseChangeAug_tmul]
        rfl
      | add a₁ a₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  exact ext_subsingleton_of_iso (Iso.refl _) isoAug.symm (n + 1) h1

/-- **Corollary B (`SymmetricTachikawaRefutation`)** from the integral augmented refutation data
of Theorem A. -/
theorem symmetricTachikawaRefutation_of_integralData
    (Δ : Type) [Ring Δ] [Module.Free ℤ Δ] [Module.Finite ℤ Δ] (ε : Δ →+* ℤ)
    (hGradeZ : InfiniteGrade Δ (ModuleCat.of Δ (AugModR ℤ Δ ε.toIntAlgHom)))
    (hSelfZ : ∀ n, Subsingleton (Ext (ModuleCat.of Δ (AugModR ℤ Δ ε.toIntAlgHom))
      (ModuleCat.of Δ (AugModR ℤ Δ ε.toIntAlgHom)) (n + 1))) :
    SymmetricTachikawaRefutation.{u} := by
  let S := SymTrivExt Δ
  let εS : S →+* ℤ := ε.comp SymTrivExt.proj
  have hSym : IsSymmetricIntAlgebra S := SymTrivExt.isSymmetricIntAlgebra
  have hPdS : ∀ (R : Type u) [CommRing R] [Nontrivial R],
      projectiveDimension (ModuleCat.of (R ⊗[ℤ] S) (AugMod εS R)) = ⊤ := fun R _ _ ↦ by
    by_contra hne
    obtain ⟨d, hd⟩ := (projectiveDimension_ne_top_iff (ModuleCat.of (R ⊗[ℤ] S) (AugMod εS R))).mp hne
    have hΔd : HasProjectiveDimensionLE (ModuleCat.of (R ⊗[ℤ] Δ) (AugMod ε R)) d := by
      rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
      intro i hi W e
      cases i with
      | zero => omega
      | succ m =>
        have hSW : Subsingleton (Ext (ModuleCat.of (R ⊗[ℤ] S) (AugMod εS R))
            ((ModuleCat.restrictScalars (TildeMod.quotient R)).obj W)
            (m + 1)) :=
          HasProjectiveDimensionLT.subsingleton (ModuleCat.of (R ⊗[ℤ] S) (AugMod εS R)) (d + 1)
            (m + 1) hi _
        have hW := (symTrivExt_ext_succ_iff ε hGradeZ R W m).mp hSW
        exact hW.elim e 0
    have hle : projectiveDimension (ModuleCat.of (R ⊗[ℤ] Δ) (AugMod ε R)) ≠ ⊤ :=
      (projectiveDimension_ne_top_iff _).mpr ⟨d, hΔd⟩
    exact hle (augPd_baseChange ε hGradeZ R).2
  have hNpS : ∀ (R : Type u) [CommRing R] [Nontrivial R],
      ¬ Module.Projective (R ⊗[ℤ] S) (AugMod εS R) := fun R _ _ hP ↦ by
    have hCat : Projective (ModuleCat.of (R ⊗[ℤ] S) (AugMod εS R)) :=
      (IsProjective.iff_projective (R := R ⊗[ℤ] S) (AugMod εS R)).mp hP
    have hle0 : HasProjectiveDimensionLE (ModuleCat.of (R ⊗[ℤ] S) (AugMod εS R)) 0 :=
      projective_iff_hasProjectiveDimensionLT_one.mp hCat
    exact ((projectiveDimension_ne_top_iff _).mpr ⟨0, hle0⟩) (hPdS R)
  refine ⟨S, inferInstance, inferInstance, inferInstance, hSym, εS,
    fun R _ _ ↦ ⟨hNpS R, hPdS R, fun n ↦ symTrivExt_selfExt_of ε hGradeZ R (augSelf_baseChange ε hSelfZ R) n⟩,
    fun k _ ↦ isSimpleModule_augMod εS k, ?_⟩
  -- Part 2: `Γ = EndOp S L_ℤ`.
  let LZ := AugModR ℤ S εS.toIntAlgHom
  let Γ := EndOp S LZ
  obtain ⟨hΓfin, hΓfree⟩ := endOp_finite_free_int (Λ := S) (M := LZ)
  have hext1_p : ∀ (p : ℕ) [Fact p.Prime],
      Subsingleton (Ext (BaseMod.cat (ZMod p) S (S × LZ))
        (BaseMod.cat (ZMod p) S (S × LZ)) 1) := by
    intro p _
    have hInjSp : Injective (ModuleCat.of (BaseAlg (ZMod p) S) (BaseAlg (ZMod p) S)) :=
      (Module.injective_iff_injective_object (R := BaseAlg (ZMod p) S)
        (M := BaseAlg (ZMod p) S)).mp
        (selfInjective_of_isSymmetricIntAlgebra hSym (ZMod p))
    have hLp : Subsingleton (Ext (BaseMod.cat (ZMod p) S LZ) (BaseMod.cat (ZMod p) S LZ) 1) := by
      let eL : BaseMod.cat (ZMod p) S LZ ≅ ModuleCat.of (BaseAlg (ZMod p) S) (AugMod εS (ZMod p)) :=
        (baseModAugEquiv εS (ZMod p)).toModuleIso
      have hS0 := symTrivExt_selfExt_of ε hGradeZ (ZMod p) (augSelf_baseChange ε hSelfZ (ZMod p)) 0
      exact ext_subsingleton_of_iso eL eL 1 hS0
    let eP : BaseMod.cat (ZMod p) S (S × LZ) ≅
        ModuleCat.of (BaseAlg (ZMod p) S) (BaseAlg (ZMod p) S × BaseMod (ZMod p) S LZ) :=
      (prodBaseEquiv (Λ := S) (M := LZ) (ZMod p)).toModuleIso
    exact ext_subsingleton_of_iso eP eP 1
      (ext_prod_subsingleton 0 hLp (Ext.subsingleton_of_injective _ _ 0))
  let eL : LZ ≃ₗ[S] AugInt εS :=
    { toFun := fun x ↦ (x.val : ℤ)
      invFun := fun x ↦ ⟨(x : ℤ)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨Γ, inferInstance, hΓfree, hΓfin,
    EndOp.toOpEquiv.trans (((LinearEquiv.refl S S).prodCongr eL).conjRingEquiv.op), fun k _ ↦ ?_⟩
  let Φ : BaseAlg k Γ ≃ₐ[k] EndOp (BaseAlg k S) (BaseMod k S LZ) :=
    endOpBaseChangeEquiv (Λ := S) (M := LZ) hext1_p k
  obtain ⟨tr_k, hsym_k, hbij_k⟩ := symmetricTraceBaseChange hSym k
  have _ : FiniteDimensional k (BaseAlg k S) := finite_tensor_of_finite k S
  have hNpLk : ¬ Module.Projective (BaseAlg k S) (BaseMod k S LZ) := fun hP ↦
    hNpS k (Module.Projective.of_equiv (baseModAugEquiv εS k))
  have hSelfLk : ∀ n : ℕ, Subsingleton (Ext (BaseMod.cat k S LZ) (BaseMod.cat k S LZ) (n + 1)) := by
    intro n
    let eL : BaseMod.cat k S LZ ≅ ModuleCat.of (BaseAlg k S) (AugMod εS k) :=
      (baseModAugEquiv εS k).toModuleIso
    exact ext_subsingleton_of_iso eL eL (n + 1) (symTrivExt_selfExt_of ε hGradeZ k (augSelf_baseChange ε hSelfZ k) n)
  obtain ⟨hNotInjB, hDomB, hExtB⟩ :=
    tachikawaOne_of_symmetric_selfOrthogonal tr_k hsym_k hbij_k hNpLk hSelfLk
  exact ⟨hasInfiniteDominantDimension_of_ringEquiv Φ.toRingEquiv hDomB, tachikawaOne_of_algEquiv Φ hNotInjB hExtB⟩

/-- **Theorem A implies Corollary B.** Only the fibre over the integers
is needed. The two Ext conditions on that lattice suffice in every universe. -/
theorem symmetricTachikawaRefutation_of_integralAugmented
    (h : IntegralAugmentedRefutation.{0}) : SymmetricTachikawaRefutation.{u} := by
  obtain ⟨Δ, _, _, _, ε, hΔ, _⟩ := h
  obtain ⟨_, _, _, hself, hg⟩ := hΔ ℤ
  exact symmetricTachikawaRefutation_of_integralData Δ ε ((augGrade_int_iff ε).mpr hg)
    fun n ↦ (augSelf_int_iff ε (n + 1)).mpr (hself n)

end IntegralARC.Applications
