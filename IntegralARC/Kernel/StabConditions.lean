module

public import IntegralARC.Kernel.StabData
public import IntegralARC.Kernel.MarkCorner

/-! # Fieldwise Hom conditions on the stabilized marks

Derived maps from `k ⊗ (U ⊠ Z'_W)` to `k ⊗ (V ⊠ Z'_W)[m]` vanish when derived maps from
`k ⊗ U` to `k ⊗ V` vanish in degrees `m` and `m + 1`. The proof restricts scalars to the
integral stabilized algebra, replaces `Z'_W` by `Z_W` on the target, splits `U ⊠ Z'_W` as the
cone of `U ⊠ z`, and uses the corner adjunction at the two Kronecker vertices. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated IntegralARC.Lift
open IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

section Cone

variable {R : Type} [CommRing R] {C : DifferentialGradedAlgebra.{0, 0} R}

private lemma coneTriangle_dist' {X X' : DifferentialGradedModule.{0, 0, 0} C} (g : X ⟶ X') :
    (quasiIsomorphisms' C).Q.mapTriangle.obj (mappingConeTriangle g) ∈ distTriang _ := by
  refine (quasiIsomorphisms' C).Q.map_distinguished _ ?_
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle g
  exact isomorphic_distinguished _ (associatedTriangle_mem_distTriang C f' g' hfg') _ e_cone.symm

/-- Maps out of a cone vanish in degree `m` when maps out of its target vanish in degree `m` and
maps out of its source vanish in degree `m - 1`. -/
theorem subsingleton_cone_hom {X X' : DifferentialGradedModule.{0, 0, 0} C} (g : X ⟶ X')
    (Y : derivedCategory' C) (m : ℤ)
    (h' : Subsingleton ((toDerivedCategory' C).obj X' ⟶ Y⟦m⟧))
    (h : Subsingleton ((toDerivedCategory' C).obj X ⟶ Y⟦m - 1⟧)) :
    Subsingleton ((toDerivedCategory' C).obj (coneModule g) ⟶ Y⟦m⟧) := by
  have hz : ∀ f : (toDerivedCategory' C).obj (coneModule g) ⟶ Y⟦m⟧, f = 0 := by
    intro f
    obtain ⟨f', hf'⟩ := Triangle.yoneda_exact₃ _ (coneTriangle_dist' g) f (h'.elim _ _)
    have hs : Subsingleton (((toDerivedCategory' C).obj X)⟦(1 : ℤ)⟧ ⟶ Y⟦m⟧) :=
      subsingleton_hom_of_iso (Iso.refl _)
        ((shiftFunctorAdd' (derivedCategory' C) (m - 1) 1 m (by ring)).app Y).symm
        (subsingleton_hom_shift _ _ 1 h)
    have : f' = 0 := hs.elim _ _
    rw [hf', this]
    exact Limits.comp_zero
  exact ⟨fun f₁ f₂ ↦ (hz f₁).trans (hz f₂).symm⟩

end Cone

section Contractible

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

theorem isZero_K_of_htpy {X : DifferentialGradedModule.{0, 0, 0} A} (H : Homotopic (𝟙 X) 0) :
    IsZero ((toHomotopyCategory A).obj X) := by
  rw [IsZero.iff_id_eq_zero, ← (toHomotopyCategory A).map_id,
    (Quotient.functor_map_eq_iff (homotopyRel A) _ _).mpr H]
  exact Functor.map_zero _ _ _

theorem htpy_of_isZero_K {X : DifferentialGradedModule.{0, 0, 0} A}
    (h : IsZero ((toHomotopyCategory A).obj X)) : Homotopic (𝟙 X) 0 :=
  (Quotient.functor_map_eq_iff (homotopyRel A) _ _).mp (h.eq_of_src _ _)

theorem isZero_Q_of_htpy {X : DifferentialGradedModule.{0, 0, 0} A} (H : Homotopic (𝟙 X) 0) :
    IsZero ((toDerivedCategory' A).obj X) :=
  Functor.map_isZero (quasiIsomorphisms' A).Q (isZero_K_of_htpy H)

end Contractible

/-- A contraction of a module over `k ⊗ B` is a contraction of its restriction. -/
theorem htpy_restrictBC (k : Type) [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    {N : DifferentialGradedModule.{0, 0, 0} (baseChangeDGA k B)} (H : Homotopic (𝟙 N) 0) :
    Homotopic (𝟙 (restrictBC k N)) 0 := by
  obtain ⟨H⟩ := H
  let L : (restrictBC k N).M →ₗ[(B.A)ᵐᵒᵖ] (restrictBC k N).M :=
    { toFun := fun x ↦ H.toLinearMap x
      map_add' := fun x y ↦ H.toLinearMap.map_add x y
      map_smul' := fun a x ↦ H.toLinearMap.map_smul (MulOpposite.op (baseIncl k a.unop)) x }
  exact ⟨⟨L, fun n x hx ↦ H.map_grading n x hx, fun x ↦ H.homotopy_eq x⟩⟩

/-- A contraction passes to the corner. -/
theorem htpy_cornerMod {R : Type} [CommRing R] {A₁ : DifferentialGradedAlgebra.{0, 0} R}
    {W : FiniteDirectedDGA R} (w : Fin W.numVertices)
    {Y : DifferentialGradedModule.{0, 0, 0} (tensorProduct A₁ W.toDGA)} (H : Homotopic (𝟙 Y) 0) :
    Homotopic (𝟙 (cornerMod A₁ W w Y)) 0 := by
  obtain ⟨H⟩ := H
  let E := cornerW A₁ W w
  have hfix : ∀ y : (cornerMod A₁ W w Y).M,
      MulOpposite.op E.f • H.toLinearMap (E.val Y y) = H.toLinearMap (E.val Y y) := fun y ↦ by
    rw [← H.toLinearMap.map_smul, E.val_mem]
  let L : (cornerMod A₁ W w Y).M →ₗ[(A₁.A)ᵐᵒᵖ] (cornerMod A₁ W w Y).M :=
      { toFun := fun y ↦ E.elt Y (H.toLinearMap (E.val Y y)) (hfix y)
        map_add' := fun x y ↦ E.val_injective Y (by
          change H.toLinearMap (E.val Y (x + y)) = H.toLinearMap (E.val Y x) + H.toLinearMap (E.val Y y)
          rw [E.val_add, map_add])
        map_smul' := fun a y ↦ E.val_injective Y (by
          change H.toLinearMap (MulOpposite.op E.f • (MulOpposite.op
              ((tensorInclLeft A₁ W.toDGA).toAlgebraHom a.unop) • E.val Y y)) =
            MulOpposite.op E.f • (MulOpposite.op ((tensorInclLeft A₁ W.toDGA).toAlgebraHom a.unop) •
              H.toLinearMap (E.val Y y))
          rw [H.toLinearMap.map_smul, H.toLinearMap.map_smul]) }
  exact ⟨⟨L, fun n y hy ↦ H.map_grading n (E.val Y y) hy,
    fun y ↦ E.val_injective Y (H.homotopy_eq (E.val Y y))⟩⟩

section Stab

theorem kroneckerMark_bounded :
    ∀ q, q < -2 ∨ 0 < q → (kroneckerMark ℤ).grading q = ⊥ := by
  intro q hq
  match q, hq with
  | Int.ofNat 0, h => exact absurd h (by decide)
  | Int.ofNat (_ + 1), _ => rfl
  | Int.negSucc 0, _ => rfl
  | Int.negSucc 1, h => exact absurd h (by decide)
  | Int.negSucc (_ + 2), _ => rfl

theorem extFlat_kroneckerMark (A : DifferentialGradedAlgebra.{0, 0} ℤ) :
    ExtFlat A (kroneckerMark ℤ) := by
  have := (kroneckerMark_free_finite ℤ).1
  exact extFlat_of_projective _ (-2) 0 kroneckerMark_bounded

variable (k : Type) [Field k] (B : FiniteDirectedDGA ℤ)

/-- The restricted scalar extension of `V ⊠ Z'_W` is `V' ⊠ Z_W` in the derived category, where
`V' = (k ⊗ V)|_B`. -/
def stabTargetIso (V : DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    (toDerivedCategory' (stabFD B).toDGA).obj (restrictBC k (baseChangeDGMod k (stabMark B V))) ≅
      (toDerivedCategory' (stabFD B).toDGA).obj
        (dgExtModule (restrictBC k (baseChangeDGMod k V)) (kroneckerMark ℤ)) :=
  let h := isIso_Q_map_dgExtMap_right_of_flat B (restrictBC k (baseChangeDGMod k V))
    (kroneckerMarkResMap ℤ) (inferInstanceAs (IsIso ((toDerivedCategory' (kroneckerDGA ℤ).toDGA).map
      (kroneckerMarkResMap ℤ))))
    (extFlat_of_cell (kroneckerDGA ℤ) (kroneckerMarkRes_cell ℤ)) (extFlat_kroneckerMark _)
  (toDerivedCategory' (stabFD B).toDGA).mapIso (bcExtIso k V (kroneckerMarkRes ℤ)).symm ≪≫
    @asIso _ _ _ _ _ h

variable {B}

/-- The corner of `V' ⊠ Z_W` at vertex `0` is `V'`. -/
def corner0Iso (V : DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    (toDerivedCategory' B.toDGA).obj
        (cornerMod B.toDGA (kroneckerDGA ℤ) (kv0 ℤ) (dgExtModule V (kroneckerMark ℤ))) ≅
      (toDerivedCategory' B.toDGA).obj V :=
  (toDerivedCategory' B.toDGA).mapIso ((markCorner0 ℤ).cornerIso V).symm ≪≫
    qShiftIso V _ ≪≫ (shiftFunctorZero' (derivedCategory' B.toDGA) (-(markCorner0 ℤ).q)
      (by simp [markCorner0])).app _

/-- The corner of `V' ⊠ Z_W` at vertex `1` is `V'[2]`. -/
def corner1Iso (V : DifferentialGradedModule.{0, 0, 0} B.toDGA) :
    (toDerivedCategory' B.toDGA).obj
        (cornerMod B.toDGA (kroneckerDGA ℤ) (kv1 ℤ) (dgExtModule V (kroneckerMark ℤ))) ≅
      ((toDerivedCategory' B.toDGA).obj V)⟦(2 : ℤ)⟧ :=
  (toDerivedCategory' B.toDGA).mapIso ((markCorner1 ℤ).cornerIso V).symm ≪≫
    qShiftIso V _ ≪≫ eqToIso (by simp [markCorner1])

theorem stab_corner0 {U : DifferentialGradedModule.{0, 0, 0} B.toDGA} (hU : B.HasFiniteVertexCell U)
    (V : DifferentialGradedModule.{0, 0, 0} B.toDGA) (j : ℤ)
    (h : Subsingleton ((toDerivedCategory' B.toDGA).obj U ⟶ ((toDerivedCategory' B.toDGA).obj V)⟦j⟧)) :
    Subsingleton ((toDerivedCategory' (stabFD B).toDGA).obj
        (dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv0 ℤ))) ⟶
      ((toDerivedCategory' (stabFD B).toDGA).obj (dgExtModule V (kroneckerMark ℤ)))⟦j⟧) :=
  subsingleton_extP_of_corner_shift (kroneckerDGA ℤ) (kv0 ℤ) B hU _ j
    (subsingleton_hom_of_iso (Iso.refl _) ((CategoryTheory.shiftFunctor _ j).mapIso (corner0Iso V).symm) h)

theorem stab_corner1 {U : DifferentialGradedModule.{0, 0, 0} B.toDGA} (hU : B.HasFiniteVertexCell U)
    (V : DifferentialGradedModule.{0, 0, 0} B.toDGA) (j : ℤ)
    (h : Subsingleton ((toDerivedCategory' B.toDGA).obj U ⟶
      ((toDerivedCategory' B.toDGA).obj V)⟦j + 2⟧)) :
    Subsingleton ((toDerivedCategory' (stabFD B).toDGA).obj
        (dgExtModule U ((kroneckerDGA ℤ).vertexProj (kv1 ℤ))) ⟶
      ((toDerivedCategory' (stabFD B).toDGA).obj (dgExtModule V (kroneckerMark ℤ)))⟦j⟧) :=
  subsingleton_extP_of_corner_shift (kroneckerDGA ℤ) (kv1 ℤ) B hU _ j
    (subsingleton_hom_of_iso (Iso.refl _)
      ((shiftFunctorAdd' (derivedCategory' B.toDGA) 2 j (j + 2) (by ring)).app _ ≪≫
        (CategoryTheory.shiftFunctor _ j).mapIso (corner1Iso V).symm) h)

theorem stabMark_cell {U : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (hU : B.HasFiniteVertexCell U) : (stabFD B).HasFiniteVertexCell (stabMark B U) :=
  hasFiniteVertexCell_dgExtModule B (kroneckerDGA ℤ) hU (kroneckerMarkRes_cell ℤ)

/-- **Fieldwise Hom vanishing passes to the stabilized marks.** -/
theorem stabMark_subsingleton {U : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (hU : B.HasFiniteVertexCell U) (V : DifferentialGradedModule.{0, 0, 0} B.toDGA) (m : ℤ)
    (h0 : Subsingleton (fMark k B U ⟶ (fMark k B V)⟦m⟧))
    (h1 : Subsingleton (fMark k B U ⟶ (fMark k B V)⟦m + 1⟧)) :
    Subsingleton (fMark k (stabFD B) (stabMark B U) ⟶ (fMark k (stabFD B) (stabMark B V))⟦m⟧) := by
  rw [← subsingleton_fMark_shift_iff k (stabFD B) (stabMark_cell hU) (stabMark B V) m]
  rw [← subsingleton_fMark_shift_iff k B hU V m] at h0
  rw [← subsingleton_fMark_shift_iff k B hU V (m + 1)] at h1
  refine subsingleton_hom_of_iso
    ((toDerivedCategory' _).mapIso (dgExtModule_cone_right_iso U (kroneckerZMap ℤ)).symm)
    ((CategoryTheory.shiftFunctor _ m).mapIso (stabTargetIso k B V).symm) ?_
  refine subsingleton_cone_hom _ _ m ?_ ?_
  · exact stab_corner0 hU _ m h0
  · exact stab_corner1 hU _ (m - 1) (by rwa [show m - 1 + 2 = m + 1 by ring])

/-- **Nonzero marks stay nonzero after stabilization.** -/
theorem stabMark_nonzero {U : DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (hU : B.HasFiniteVertexCell U) (h : ¬ IsZero (fMark k B U)) :
    ¬ IsZero (fMark k (stabFD B) (stabMark B U)) := by
  intro hz
  apply h
  have hP := (baseChangeDGMod_hasFiniteVertexCell k (stabFD B) (stabMark_cell hU)).leftOrthogonal_acyclic
  have H1 : Homotopic (𝟙 (baseChangeDGMod k (stabMark B U))) 0 :=
    homotopic_of_map_eq hP (hz.eq_of_src _ _)
  have H2 := htpy_restrictBC k H1
  have hK : IsZero ((toHomotopyCategory (stabFD B).toDGA).obj
      (dgExtModule (restrictBC k (baseChangeDGMod k U)) (kroneckerMarkRes ℤ))) :=
    (isZero_K_of_htpy H2).of_iso ((toHomotopyCategory _).mapIso (bcExtIso k U (kroneckerMarkRes ℤ)))
  have H4 := htpy_cornerMod (A₁ := B.toDGA) (W := kroneckerDGA ℤ) (kv0 ℤ) (htpy_of_isZero_K hK)
  have hz4 := isZero_Q_of_htpy H4
  have hV : IsZero ((toDerivedCategory' B.toDGA).obj (restrictBC k (baseChangeDGMod k U))) :=
    hz4.of_iso (((shiftFunctorZero' (derivedCategory' B.toDGA) (-(markResCorner0 ℤ).q)
      (by simp [markResCorner0])).app _).symm ≪≫ (qShiftIso _ _).symm ≪≫
      (toDerivedCategory' B.toDGA).mapIso ((markResCorner0 ℤ).cornerIso _))
  have hs : Subsingleton ((toDerivedCategory' B.toDGA).obj U ⟶
      (toDerivedCategory' B.toDGA).obj (restrictBC k (baseChangeDGMod k U))) :=
    ⟨fun a b ↦ hV.eq_of_tgt a b⟩
  rw [subsingleton_restrictBC_iff k B hU] at hs
  exact (IsZero.iff_id_eq_zero _).mpr (hs.elim _ _)

variable {k}

/-- **Fieldwise conditions on the marks give them on the stabilized marks.** -/
theorem FieldMarkConditions.stab {U : ℕ → DifferentialGradedModule.{0, 0, 0} B.toDGA}
    (h : FieldMarkConditions k B U) (hU : ∀ n, B.HasFiniteVertexCell (U n)) :
    FieldMarkConditions k (stabFD B) (fun n ↦ stabMark B (U n)) where
  nonzero := stabMark_nonzero k (hU 0) h.nonzero
  self j hj := stabMark_subsingleton k (hU 0) (U 0) j (h.self j hj) (h.self (j + 1) (by omega))
  laterToFirst n hn j := stabMark_subsingleton k (hU n) (U 0) j (h.laterToFirst n hn j)
    (h.laterToFirst n hn (j + 1))

end Stab

/-- Stabilize the marks, then use the common shift construction. -/
theorem StabOrbitData.exists_returningOrbit (S : StabOrbitData) (P : MarkProperty)
    (hP : ∀ m : ℤ, P (stabFD S.B)
      (DifferentialGradedModule.shift (stabMark S.B (S.U 0)) m)) :
    ∃ I : IntegralReturningOrbit, I.supJ < I.infP ∧ P I.D I.P := by
  have hB := S.supported
  obtain ⟨K, hK, hKe⟩ := exists_stab_orbit_kernel S.B S.Ls S.Rs S.hL S.hR S.M S.hM S.hMr S.M_L
    S.M_R S.hML_c S.hMR_c S.hML_loc S.hMR_loc S.U S.hU S.hUL S.hUR S.eBack S.eAdv
  obtain ⟨zlo, zhi, hZb⟩ := (kroneckerMarkRes_cell ℤ).bounded
  let _ : IsSupportedIn (stabFD S.B).toDGA (S.dB + 2) := isSupportedIn_tensorFD S.B (kroneckerDGA ℤ)
  let T : ShiftOrbitData :=
    { D := stabFD S.B
      d₀ := S.dB + 2
      K := K
      kernelCell := hK
      Y := fun n ↦ stabMark S.B (S.U n)
      markCell := fun n ↦ hasFiniteVertexCell_dgExtModule S.B (kroneckerDGA ℤ) (S.hU n)
        (kroneckerMarkRes_cell ℤ)
      advance := fun n ↦ (hKe n).1
      back := fun n ↦ (hKe n).2
      top := S.top + zhi
      slope := S.slope
      markTop := fun n j hj ↦ by
        obtain ⟨lo, _hi, hlo⟩ := (S.hU n).bounded
        refine dgExt_grading_eq_bot (a := lo) (b := S.top + n * S.slope) (c := zlo) (d := zhi)
          (S.U n) (kroneckerMarkRes ℤ) (fun q hq ↦ ?_) hZb j (Or.inr (by omega))
        rcases hq with hq | hq
        · exact hlo q (Or.inl hq)
        · exact S.markTop n q hq
      rational := S.rational.stab S.hU
      prime := fun p _ ↦ (S.prime p).stab S.hU }
  exact T.exists_returningOrbit P hP

end IntegralARC.Kernel

