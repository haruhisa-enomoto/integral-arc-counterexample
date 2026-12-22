module

public import IntegralARC.Kernel.KroneckerMarkRes
public import IntegralARC.Kernel.KunnethTensor
public import IntegralARC.Kernel.KProjExt
public import IntegralARC.Kernel.IdempotentCorner
public import IntegralARC.Kernel.DiagTensor

/-! # Killing the stabilized left tests

For a module `U` over `B` and the cell resolution `Z'_W` of the Kronecker mark, the tensor of
`U ⊠ Z'_W` with every stabilized left bimodule test over `B ⊗ W` is acyclic, given that `U`
kills the left bimodule tests over `B`. The test rearranges by the middle-four interchange and
the Künneth isomorphism into an exterior product with one acyclic factor and one bounded
projective factor. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedModule DifferentialGradedAlgebra DifferentialGraded.Bimodule

variable {R : Type} [CommRing R]

section Bounded

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}

/-- The exterior product of bounded modules is bounded. -/
theorem dgExt_grading_eq_bot (N : DifferentialGradedModule.{0, 0, 0} A₁)
    (V : DifferentialGradedModule.{0, 0, 0} A₂) {a b c d : ℤ}
    (hN : ∀ q, q < a ∨ b < q → N.grading q = ⊥) (hV : ∀ q, q < c ∨ d < q → V.grading q = ⊥) :
    ∀ m, m < a + c ∨ b + d < m → (dgExtModule N V).grading m = ⊥ := by
  intro m hm
  change dgExtGrading N V m = ⊥
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨p, q, x, y, hx, hy, hpq, rfl⟩
  by_cases hp : p < a ∨ b < p
  · rw [hN p hp] at hx
    rw [(Submodule.mem_bot R).mp hx, TensorProduct.zero_tmul]
  · rw [hV q (by omega)] at hy
    rw [(Submodule.mem_bot R).mp hy, TensorProduct.tmul_zero]

/-- Exterior product of a bounded projective module with an acyclic one is acyclic. -/
theorem acyclic_dgExtModule_right (L : DifferentialGradedModule.{0, 0, 0} A₁)
    [Module.Projective R L.M] (a b : ℤ) (hbdd : ∀ q, q < a ∨ b < q → L.grading q = ⊥)
    {X : DifferentialGradedModule.{0, 0, 0} A₂} (hX : X.toCochainComplex.Acyclic) :
    (dgExtModule L X).toCochainComplex.Acyclic := by
  have h : (restrictScalars (tensorSwap A₁ A₂) (dgExtModule X L)).toCochainComplex.Acyclic :=
    acyclic_dgExtModule_left X L hX a b hbdd
  rw [← isZero_dQ_iff] at h ⊢
  exact h.of_iso ((quasiIsomorphisms' _).Q.mapIso
    ((toHomotopyCategory _).mapIso (dgExtModule_swap_iso L X)))

end Bounded

section Kunneth

variable {A₁ A₂ C₁ C₂ : DifferentialGradedAlgebra.{0, 0} R}
  (U : DifferentialGradedModule.{0, 0, 0} A₁) (P : DifferentialGradedModule.{0, 0, 0} A₂)
  (K₁ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₁ C₁))
  (K₂ : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra A₂ C₂))

/-- If `U ⊗ K₁` is acyclic and `P ⊗ K₂` is bounded projective, `(U ⊠ P) ⊗ (K₁ ⊠ K₂)` is
acyclic. -/
theorem isZero_tensor_extK_left (h₁ : IsZero (UpperIdem.dQ (tensorObj (bimG K₁) U)))
    (V : DifferentialGradedModule.{0, 0, 0} C₂) [Module.Projective R V.M] (a b : ℤ)
    (hbdd : ∀ q, q < a ∨ b < q → V.grading q = ⊥) (e : tensorObj (bimG K₂) P ≅ V) :
    IsZero (UpperIdem.dQ (tensorObj (bimG (extK K₁ K₂)) (dgExtModule U P))) := by
  have h := (isZero_dQ_iff _).mpr
    (acyclic_dgExtModule_left _ V ((isZero_dQ_iff _).mp h₁) a b hbdd)
  exact h.of_iso ((quasiIsomorphisms' _).Q.mapIso ((toHomotopyCategory _).mapIso
    (kunnethIso U P K₁ K₂ ≪≫ dgExtModuleIso (Iso.refl _) e)))

/-- If `U ⊗ K₁` is bounded projective and `P ⊗ K₂` is acyclic, `(U ⊠ P) ⊗ (K₁ ⊠ K₂)` is
acyclic. -/
theorem isZero_tensor_extK_right (V : DifferentialGradedModule.{0, 0, 0} C₁)
    [Module.Projective R V.M] (a b : ℤ) (hbdd : ∀ q, q < a ∨ b < q → V.grading q = ⊥)
    (e : tensorObj (bimG K₁) U ≅ V) (h₂ : IsZero (UpperIdem.dQ (tensorObj (bimG K₂) P))) :
    IsZero (UpperIdem.dQ (tensorObj (bimG (extK K₁ K₂)) (dgExtModule U P))) := by
  have h := (isZero_dQ_iff _).mpr
    (acyclic_dgExtModule_right V a b hbdd ((isZero_dQ_iff _).mp h₂))
  exact h.of_iso ((quasiIsomorphisms' _).Q.mapIso ((toHomotopyCategory _).mapIso
    (kunnethIso U P K₁ K₂ ≪≫ dgExtModuleIso e (Iso.refl _))))

end Kunneth

section Regular

/-- A finite directed DG algebra is bounded. -/
theorem fdGrading_eq_bot (A : FiniteDirectedDGA R) :
    ∀ q, q < A.minDeg ∨ A.maxDeg < q → A.toDGA.grading q = ⊥ := by
  intro q hq
  refine (Submodule.eq_bot_iff _).mpr fun a ha ↦ ?_
  rcases hq with h | h
  · exact A.eq_zero_of_mem_grading_of_lt_minDeg h ha
  · exact A.eq_zero_of_mem_grading_of_maxDeg_lt h ha

variable {D : DifferentialGradedAlgebra.{0, 0} R}

/-- Tensoring with the free bimodule `Dᵒᵖ ⊠ D` is evaluation: `Y ⊗ (Dᵒᵖ ⊠ D) ≅ Y ⊠ D`. -/
def tensorFreeIso (Y : DifferentialGradedModule.{0, 0, 0} D) :
    tensorObj (bimG (dgExtModule (regularModule (oppAlgebra D)) (regularModule D))) Y ≅
      (evalBimodule Y).rightModule :=
  tensorIsoOfBimoduleIso (bimIso (dgExtModule_regular_iso (oppAlgebra D) D)) Y ≪≫
    (evalTensorIso Y (regularModule (tensorAlgebra D D))).symm ≪≫
    (tensorRegularIso (evalBimodule Y)).val

/-- `Y ⊠ D` has projective carrier when `Y` and `D` do. -/
theorem evalRight_projective (Y : DifferentialGradedModule.{0, 0, 0} D) [Module.Projective R Y.M]
    [Module.Projective R D.A] : Module.Projective R (evalBimodule Y).rightModule.M :=
  inferInstanceAs (Module.Projective R (TensorProduct R Y.M D.A))

/-- `Y ⊠ D` is bounded when `Y` and `D` are. -/
theorem evalRight_grading_eq_bot (Y : DifferentialGradedModule.{0, 0, 0} D) {a b c d : ℤ}
    (hY : ∀ q, q < a ∨ b < q → Y.grading q = ⊥) (hD : ∀ q, q < c ∨ d < q → D.grading q = ⊥) :
    ∀ m, m < a + c ∨ b + d < m → (evalBimodule Y).rightModule.grading m = ⊥ :=
  dgExt_grading_eq_bot Y (regΔ D) hY hD

end Regular

section Stab

variable {B W : DifferentialGradedAlgebra.{0, 0} R}

/-- The stabilized test `(X₁ ⊠ X₂) ⊠ (B ⊗ W)` is `(X₁ ⊠ B) ⊠ (X₂ ⊠ W)`. -/
def stabIso (X₁ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra B))
    (X₂ : DifferentialGradedModule.{0, 0, 0} (oppAlgebra W)) :
    dgExtModule (restrictScalars (oppTensorInv B W) (dgExtModule X₁ X₂))
        (regularModule (tensorProduct B W)) ≅
      extK (dgExtModule X₁ (regularModule B)) (dgExtModule X₂ (regularModule W)) :=
  dgExtModuleIso (Iso.refl _) (dgExtModule_regular_iso B W).symm ≪≫
    (dgExtModule_envMiddleFour_iso X₁ (regularModule B) X₂ (regularModule W)).symm

end Stab

section Kronecker

variable (B : FiniteDirectedDGA R) {ιL : Type 0} (Ls : ιL → DifferentialGradedModule.{0, 0, 0} B.oppFD.toDGA)

/-- `U ⊠ Z'_W` kills the stabilized test `L_i ⊠ Wᵒᵖ` when `U` kills `L_i`. -/
theorem isZero_stabL_inl (U : DifferentialGradedModule.{0, 0, 0} B.toDGA) (i : ιL)
    (hU : IsZero (UpperIdem.dQ (tensorObj (bimG (dgExtModule (Ls i) (regularModule B.toDGA))) U))) :
    IsZero (UpperIdem.dQ (tensorObj (bimOf (dgExtModule (stabLTests B Ls (Sum.inl i))
      (regularModule (B.tensorFD (kroneckerDGA R)).toDGA))) (dgExtModule U (kroneckerMarkRes R)))) := by
  have hZ := kroneckerMarkRes_cell R
  obtain ⟨lo, hi, hb⟩ := hZ.bounded
  have := hZ.free_finite.1
  have : Module.Free R (kroneckerDGA R).toDGA.A := FiniteDirectedDGA.instModuleFree (kroneckerDGA R)
  have := evalRight_projective (kroneckerMarkRes R)
  have h := isZero_tensor_extK_left U (kroneckerMarkRes R) (dgExtModule (Ls i) (regularModule B.toDGA))
    (dgExtModule (regularModule (oppAlgebra (kroneckerDGA R).toDGA))
      (regularModule (kroneckerDGA R).toDGA)) hU
    (evalBimodule (kroneckerMarkRes R)).rightModule (lo + (-2)) (hi + 0)
    (evalRight_grading_eq_bot _ hb (kroneckerDGA_supported R)) (tensorFreeIso _)
  exact h.of_iso ((quasiIsomorphisms' _).Q.mapIso ((toHomotopyCategory _).mapIso
    (tensorIsoOfBimoduleIso (bimIso (stabIso (Ls i)
      (regularModule (oppAlgebra (kroneckerDGA R).toDGA)))) _)))

/-- `U ⊠ Z'_W` kills the stabilized test `Bᵒᵖ ⊠ K_W^∨` for every finite cell `U`. -/
theorem isZero_stabL_inr (U : DifferentialGradedModule.{0, 0, 0} B.toDGA)
    (hU : B.HasFiniteVertexCell U) :
    IsZero (UpperIdem.dQ (tensorObj (bimOf (dgExtModule (stabLTests B Ls (Sum.inr ()))
      (regularModule (B.tensorFD (kroneckerDGA R)).toDGA))) (dgExtModule U (kroneckerMarkRes R)))) := by
  obtain ⟨lo, hi, hb⟩ := hU.bounded
  have := hU.free_finite.1
  have : Module.Free R B.toDGA.A := FiniteDirectedDGA.instModuleFree B
  have := evalRight_projective U
  have h := isZero_tensor_extK_right U (kroneckerMarkRes R)
    (dgExtModule (regularModule (oppAlgebra B.toDGA)) (regularModule B.toDGA)) (kroneckerTestOppExt R)
    (evalBimodule U).rightModule (lo + B.minDeg) (hi + B.maxDeg)
    (evalRight_grading_eq_bot U hb (fdGrading_eq_bot B)) (tensorFreeIso U)
    (isZero_markRes_tensor_testOpp R)
  exact h.of_iso ((quasiIsomorphisms' _).Q.mapIso ((toHomotopyCategory _).mapIso
    (tensorIsoOfBimoduleIso (bimIso (stabIso (regularModule (oppAlgebra B.toDGA))
      (kroneckerTestOpp R))) _)))

/-- **`U ⊠ Z'_W` kills every stabilized left test in the derived category.** This is the
test hypothesis of `nonempty_tensor_iso_of_localize_iso` over `B ⊗ W`. -/
theorem isZero_evalTensor_stabL (hL : ∀ i, B.oppFD.HasFiniteVertexCell (Ls i))
    (U : DifferentialGradedModule.{0, 0, 0} B.toDGA) (hUc : B.HasFiniteVertexCell U)
    (hU : ∀ i, IsZero (UpperIdem.dQ (tensorObj (bimG (dgExtModule (Ls i) (regularModule B.toDGA))) U)))
    (s : ιL ⊕ Unit) (n : ℤ) :
    IsZero ((derivedTensorFunctor (evalBimodule (dgExtModule U (kroneckerMarkRes R)))).obj
      ((bimodK1 (B.tensorFD (kroneckerDGA R)).oppFD (B.tensorFD (kroneckerDGA R))
        (stabLTests B Ls) s)⟦n⟧)) := by
  let BW := B.tensorFD (kroneckerDGA R)
  let F := derivedTensorFunctor (evalBimodule (dgExtModule U (kroneckerMarkRes R)))
  have hX := (hasFiniteVertexCell_dgExtModule BW.oppFD BW (stabLTests_cell B Ls hL s)
    (hasFiniteVertexCell_regularModule BW)).leftOrthogonal_acyclic
  have h0 : IsZero (F.obj (bimodK1 BW.oppFD BW (stabLTests B Ls) s)) := by
    refine IsZero.of_iso ?_ (evalDerivedIso (dgExtModule U (kroneckerMarkRes R)) hX)
    rcases s with i | u
    · exact isZero_stabL_inl B Ls U i (hU i)
    · exact isZero_stabL_inr B Ls U hUc
  exact ((CategoryTheory.shiftFunctor _ n).map_isZero h0).of_iso ((F.commShiftIso n).app _)

end Kronecker


end IntegralARC.Kernel
