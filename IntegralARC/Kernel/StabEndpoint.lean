module

public import IntegralARC.Kernel.HomDualBounds
public import IntegralARC.Kernel.DedekindEnd

/-! # From a returning kernel to a separated orbit

Supports on the finite line, shifts of the marks, and the assembly of an
`IntegralReturningOrbit` from a returning and advancing kernel over a finite directed
`ℤ`-algebra. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule

section Support

variable {R : Type} [CommRing R]

theorem fd_grading_eq_bot_of_basisDeg_ne (A : FiniteDirectedDGA R) {n : ℤ}
    (h : ∀ α, A.basisDeg α ≠ n) : A.toDGA.grading n = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun a ha ↦ ?_
  have hsum := (A.basis.sum_repr a).symm
  have hproj : ((DirectSum.decompose A.toDGA.grading a n) : A.toDGA.A) = a :=
    DirectSum.decompose_of_mem_same A.toDGA.grading ha
  rw [← hproj, hsum]
  let dec := DirectSum.decomposeAddEquiv A.toDGA.grading
  change ((A.toDGA.grading n).subtype.toAddMonoidHom
    (DFinsupp.evalAddMonoidHom n (dec (∑ α, A.basis.repr a α • A.basis α)))) = 0
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  exact DirectSum.decompose_of_mem_ne A.toDGA.grading
    (Submodule.smul_mem _ _ (A.basis_mem α)) (h α)

theorem fd_basisDeg_mem [Nontrivial R] (A : FiniteDirectedDGA R) {d : ℕ}
    [hA : IsSupportedIn A.toDGA d] (α : Fin A.dim) :
    -(d : ℤ) ≤ A.basisDeg α ∧ A.basisDeg α ≤ 0 := by
  by_contra hc
  have hbot := hA.grading_eq_bot (A.basisDeg α) (by omega)
  have := A.basis_mem α
  rw [hbot, Submodule.mem_bot] at this
  exact A.basis.ne_zero α this

theorem isSupportedIn_tensorFD [Nontrivial R] (A B : FiniteDirectedDGA R) {d₁ d₂ : ℕ}
    [IsSupportedIn A.toDGA d₁] [IsSupportedIn B.toDGA d₂] :
    IsSupportedIn (A.tensorFD B).toDGA (d₁ + d₂) where
  grading_eq_bot n hn := by
    refine fd_grading_eq_bot_of_basisDeg_ne (A.tensorFD B) fun γ hγ ↦ ?_
    have h1 := fd_basisDeg_mem A (d := d₁) (finProdFinEquiv.symm γ).1
    have h2 := fd_basisDeg_mem B (d := d₂) (finProdFinEquiv.symm γ).2
    change A.basisDeg (finProdFinEquiv.symm γ).1 + B.basisDeg (finProdFinEquiv.symm γ).2 = n at hγ
    push_cast at hn
    omega

instance isSupportedIn_kronecker : IsSupportedIn (kroneckerDGA R).toDGA 2 where
  grading_eq_bot n hn := kroneckerDGA_supported R n (by push_cast at hn; exact hn)

end Support

section SquareZero

variable (B : DifferentialGradedAlgebra.{0, 0} ℤ) (J : Bimodule B B)

/-- The square-zero extension is `B ⊕ J` as an abelian group. -/
def sqzAddEquiv : (squareZeroExt B J).A ≃+ B.A × J.rightModule.M where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  map_add' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

theorem sqz_free_finite [Module.Free ℤ B.A] [Module.Finite ℤ B.A]
    [Module.Free ℤ J.rightModule.M] [Module.Finite ℤ J.rightModule.M] :
    Module.Free ℤ (squareZeroExt B J).A ∧ Module.Finite ℤ (squareZeroExt B J).A :=
  ⟨Module.Free.of_equiv (sqzAddEquiv B J).toIntLinearEquiv.symm,
    Module.Finite.equiv (sqzAddEquiv B J).toIntLinearEquiv.symm⟩

/-- Freeness over `ℤ` does not depend on the chosen `ℤ`-module structure. -/
theorem free_int_congr {X : Type} [AddCommGroup X] (i₁ i₂ : Module ℤ X)
    (h : @Module.Free ℤ X _ _ i₁) : @Module.Free ℤ X _ _ i₂ := by
  rwa [Subsingleton.elim i₂ i₁]

theorem finite_int_congr {X : Type} [AddCommGroup X] (i₁ i₂ : Module ℤ X)
    (h : @Module.Finite ℤ X _ _ i₁) : @Module.Finite ℤ X _ _ i₂ := by
  rwa [Subsingleton.elim i₂ i₁]

theorem isSupportedIn_sqz {d : ℕ} [hB : IsSupportedIn B d]
    (hJ : ∀ n : ℤ, (n < -(d : ℤ) ∨ 0 < n) → J.rightModule.grading n = ⊥) :
    IsSupportedIn (squareZeroExt B J) d where
  grading_eq_bot n hn := by
    refine le_bot_iff.mp fun x hx ↦ ?_
    have h1 : x.fst = 0 := by
      have := hx.1
      rw [hB.grading_eq_bot n hn, Submodule.mem_bot] at this
      exact this
    have h2 : x.snd = 0 := by
      have := hx.2
      rw [hJ n hn, Submodule.mem_bot] at this
      exact this
    rw [Submodule.mem_bot]
    exact SquareZeroExtCarrier.ext h1 h2

end SquareZero

section ShiftTransport

variable {C : Type*} [Category C]

theorem subsingleton_hom_of_iso {X X' Y Y' : C} (e₁ : X ≅ X') (e₂ : Y ≅ Y')
    (h : Subsingleton (X ⟶ Y)) : Subsingleton (X' ⟶ Y') := by
  refine ⟨fun f g ↦ ?_⟩
  have := h.elim (e₁.hom ≫ f ≫ e₂.inv) (e₁.hom ≫ g ≫ e₂.inv)
  simpa using this

theorem isDedekindFinite_of_iso {X Y : C} (e : X ≅ Y) (h : IsDedekindFiniteMonoid (End X)) :
    IsDedekindFiniteMonoid (End Y) := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  have h1 : e.conj.symm (a * b) = e.conj.symm 1 := by rw [hab]
  rw [map_mul, map_one] at h1
  have h2 := h.mul_eq_one_symm h1
  rw [← map_mul] at h2
  have h3 := congrArg e.conj h2
  simpa using h3

variable [HasShift C ℤ]

theorem subsingleton_hom_shift (X Y : C) (c : ℤ) (h : Subsingleton (X ⟶ Y)) :
    Subsingleton (X⟦c⟧ ⟶ Y⟦c⟧) := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨f', rfl⟩ := (shiftFunctor C c).map_surjective f
  obtain ⟨g', rfl⟩ := (shiftFunctor C c).map_surjective g
  rw [h.elim f' g']

theorem isDedekindFinite_shift (X : C) (c : ℤ) (h : IsDedekindFiniteMonoid (End X)) :
    IsDedekindFiniteMonoid (End (X⟦c⟧)) := by
  refine ⟨fun {a b} hab ↦ ?_⟩
  obtain ⟨a', ha⟩ := (shiftFunctor C c).map_surjective a.asHom
  obtain ⟨b', hb⟩ := (shiftFunctor C c).map_surjective b.asHom
  have hab' : b.asHom ≫ a.asHom = 𝟙 _ := by
    have := congrArg End.asHom hab
    simpa using this
  have h1 : (shiftFunctor C c).map (b' ≫ a') = (shiftFunctor C c).map (𝟙 X) := by
    rw [Functor.map_comp, CategoryTheory.Functor.map_id, ha, hb, hab']
  have h2 : End.of a' * End.of b' = 1 := by
    ext
    simpa using (shiftFunctor C c).map_injective h1
  have h3 := congrArg End.asHom (h.mul_eq_one_symm h2)
  simp only [End.mul_asHom, End.one_asHom] at h3
  ext
  simp only [End.mul_asHom, End.one_asHom]
  rw [← ha, ← hb, ← Functor.map_comp, h3, CategoryTheory.Functor.map_id]

theorem not_isZero_shift {X : C} (c : ℤ) (h : ¬ IsZero X) : ¬ IsZero (X⟦c⟧) := by
  intro hz
  apply h
  refine ⟨fun Y ↦ ⟨{ default := (shiftFunctor C c).preimage (hz.to_ (Y⟦c⟧)), uniq := ?_ }⟩,
    fun Y ↦ ⟨{ default := (shiftFunctor C c).preimage (hz.from_ (Y⟦c⟧)), uniq := ?_ }⟩⟩
  · exact fun f ↦ (shiftFunctor C c).map_injective (hz.eq_of_src _ _)
  · exact fun f ↦ (shiftFunctor C c).map_injective (hz.eq_of_tgt _ _)

theorem subsingleton_hom_shifted [Preadditive C] (F G : C) (a b j : ℤ)
    (h : Subsingleton (F ⟶ G⟦b + j - a⟧)) : Subsingleton (F⟦a⟧ ⟶ G⟦b⟧⟦j⟧) :=
  subsingleton_hom_of_iso (Iso.refl _)
    (((shiftFunctorAdd' C (b + j - a) a (b + j) (by ring)).app G).symm ≪≫
      (shiftFunctorAdd' C b j (b + j) rfl).app G)
    (subsingleton_hom_shift F _ a h)

end ShiftTransport

section FieldMarks

variable (k : Type) [Field k] (D : FiniteDirectedDGA ℤ)

/-- The fieldwise Hom conditions on a sequence of integral marks. -/
structure FieldMarkConditions (Y : ℕ → DifferentialGradedModule.{0, 0, 0} D.toDGA) : Prop where
  nonzero : ¬ IsZero (fMark k D (Y 0))
  self : ∀ j : ℤ, 0 < j → Subsingleton (fMark k D (Y 0) ⟶ (fMark k D (Y 0))⟦j⟧)
  laterToFirst : ∀ n : ℕ, 0 < n → ∀ j : ℤ,
    Subsingleton (fMark k D (Y n) ⟶ (fMark k D (Y 0))⟦j⟧)

/-- Scalar extension of a shifted mark. -/
def fMarkShiftIso (X : DifferentialGradedModule.{0, 0, 0} D.toDGA) (c : ℤ) :
    fMark k D (DifferentialGradedModule.shift X c) ≅ (fMark k D X)⟦c⟧ :=
  (toDerivedCategory' (baseChangeDGA k D.toDGA)).mapIso (baseChangeDGMod_shift_iso k X c) ≪≫
    qShiftIso (baseChangeDGMod k X) c

variable {k D}

/-- The fieldwise conditions survive the shifts `Y n [m - n s]`. -/
theorem FieldMarkConditions.shift {Y : ℕ → DifferentialGradedModule.{0, 0, 0} D.toDGA}
    (h : FieldMarkConditions k D Y) (m s : ℤ) :
    FieldMarkConditions k D (fun n ↦ DifferentialGradedModule.shift (Y n) (m - n * s)) where
  nonzero := by
    intro hz
    exact not_isZero_shift (m - ((0 : ℕ) : ℤ) * s) h.nonzero
      (hz.of_iso (fMarkShiftIso k D (Y 0) _).symm)
  self j hj := by
    refine subsingleton_hom_of_iso (fMarkShiftIso k D (Y 0) _).symm
      ((CategoryTheory.shiftFunctor _ j).mapIso (fMarkShiftIso k D (Y 0) _).symm) ?_
    refine subsingleton_hom_shifted _ _ _ _ _ ?_
    have := h.self j hj
    rwa [add_sub_cancel_left]
  laterToFirst n hn j := by
    refine subsingleton_hom_of_iso (fMarkShiftIso k D (Y n) _).symm
      ((CategoryTheory.shiftFunctor _ j).mapIso (fMarkShiftIso k D (Y 0) _).symm) ?_
    exact subsingleton_hom_shifted _ _ _ _ _ (h.laterToFirst n hn _)

end FieldMarks

section Assembly

/-- Integral data before shifting: a finite cell kernel over the enveloping algebra, finite
cell marks advanced by tensor with its Hom dual and returned by tensor with it, a linear top
bound on the marks, and the fieldwise Hom conditions. -/
structure ShiftOrbitData where
  D : FiniteDirectedDGA ℤ
  d₀ : ℕ
  [supported : IsSupportedIn D.toDGA d₀]
  K : DifferentialGradedModule.{0, 0, 0} D.envelopingFD.toDGA
  kernelCell : D.envelopingFD.HasFiniteVertexCell K
  Y : ℕ → DifferentialGradedModule.{0, 0, 0} D.toDGA
  markCell : ∀ n, D.HasFiniteVertexCell (Y n)
  advance : ∀ n, Nonempty ((toDerivedCategory' D.toDGA).obj
    (tensorObj' (homDualBimodule (bimOf K)) (Y n)) ≅ (toDerivedCategory' D.toDGA).obj (Y (n + 1)))
  back : ∀ n, Nonempty ((toDerivedCategory' D.toDGA).obj (tensorObj' (bimOf K) (Y (n + 1))) ≅
    (toDerivedCategory' D.toDGA).obj (Y n))
  top : ℤ
  slope : ℤ
  markTop : ∀ (n : ℕ) (j : ℤ), top + n * slope < j → (Y n).grading j = ⊥
  rational : FieldMarkConditions ℚ D Y
  prime : ∀ (p : ℕ) [Fact p.Prime], FieldMarkConditions (ZMod p) D Y

theorem shift_grading_eq_bot {A : DifferentialGradedAlgebra.{0, 0} ℤ}
    (X : DifferentialGradedModule.{0, 0, 0} A) (c j : ℤ) (h : X.grading (j + c) = ⊥) :
    (DifferentialGradedModule.shift X c).grading j = ⊥ := h

/-- A condition on one mark over a finite directed integral DG algebra. -/
abbrev MarkProperty :=
  ∀ D : FiniteDirectedDGA ℤ, DifferentialGradedModule.{0, 0, 0} D.toDGA → Prop

/-- Shift the kernel and the marks to separate the ideal strictly from the first
mark. Any property of all shifts of that mark survives the construction. -/
theorem ShiftOrbitData.exists_returningOrbit (S : ShiftOrbitData) (P : MarkProperty)
    (hP : ∀ m : ℤ, P S.D (DifferentialGradedModule.shift (S.Y 0) m)) :
    ∃ I : IntegralReturningOrbit, I.supJ < I.infP ∧ P I.D I.P := by
  have hD := S.supported
  obtain ⟨loK, hiK, hKb⟩ := S.kernelCell.bounded
  obtain ⟨lo₀, hi₀, hYb⟩ := (S.markCell 0).bounded
  let c : ℤ := max 0 ((S.d₀ : ℤ) + hiK - loK + 1)
  let m : ℤ := S.top + c
  let sh : ℤ := min (min (loK - (S.top - lo₀) - c - 1) (-S.slope)) (min loK hiK)
  let d : ℕ := (c + loK - sh - 1).toNat
  have hc0 : 0 ≤ c := le_max_left _ _
  have hc1 : (S.d₀ : ℤ) + hiK - loK + 1 ≤ c := le_max_right _ _
  have hs1 : sh ≤ loK - (S.top - lo₀) - c - 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hs2 : sh ≤ -S.slope := (min_le_left _ _).trans (min_le_right _ _)
  have hs3 : sh ≤ loK := (min_le_right _ _).trans (min_le_left _ _)
  have hs4 : sh ≤ hiK := (min_le_right _ _).trans (min_le_right _ _)
  have hd : (d : ℤ) = c + loK - sh - 1 := Int.toNat_of_nonneg (by omega)
  let T := bimOf (DifferentialGradedModule.shift S.K sh)
  let U : ℕ → DifferentialGradedModule.{0, 0, 0} S.D.toDGA :=
    fun n ↦ DifferentialGradedModule.shift (S.Y n) (m - n * sh)
  have hT : S.D.HasFiniteVertexCell T.rightModule :=
    hasFiniteVertexCell_ofTensorModule_right S.D (S.kernelCell.shift sh)
  have hJ : ∀ n : ℤ, (n < sh - S.d₀ - hiK ∨ sh - loK < n) →
      (homDualBimodule T).rightModule.grading n = ⊥ := by
    intro n hn
    refine homDual_grading_eq_bot T n fun p ↦ ?_
    by_cases hp : p + sh < loK ∨ hiK < p + sh
    · exact Or.inl (hKb (p + sh) hp)
    · exact Or.inr (hD.grading_eq_bot (p + n) (by omega))
  have hUnp : ∀ n (j : ℤ), 0 < j → (U n).grading j = ⊥ := by
    intro n j hj
    refine shift_grading_eq_bot _ _ _ (S.markTop n _ ?_)
    have : (n : ℤ) * S.slope ≤ -(n * sh) := by
      have := mul_le_mul_of_nonneg_left hs2 (Int.natCast_nonneg n)
      linarith
    omega
  let O : IntegralCellOrbit S.D T (U 0) :=
    { U := U
      cell := fun n ↦ (S.markCell n).shift _
      initial := Iso.refl _
      advance := fun n ↦ Classical.choice (nonempty_shift_orbit S.K S.kernelCell S.Y S.markCell
        S.advance S.back sh m n).1
      back := fun n ↦ Classical.choice (nonempty_shift_orbit S.K S.kernelCell S.Y S.markCell
        S.advance S.back sh m n).2
      nonpositive := hUnp }
  have hTf := hT.free_finite
  have hTf1 := hTf.1
  have hTf2 := hTf.2
  have hDf : Module.Free ℤ S.D.toDGA.A :=
    free_int_congr _ _ (@Module.Free.of_basis ℤ S.D.toDGA.A _ _ (dgaModuleHighFD S.D.toDGA) _
      S.D.basis)
  have hDf' : Module.Finite ℤ S.D.toDGA.A :=
    finite_int_congr _ _ (@Module.Finite.of_basis ℤ S.D.toDGA.A _ _ _ (dgaModuleHighFD S.D.toDGA) _
      S.D.basis)
  have hJfree := homDual_free_finite T (Finset.Icc (sh - S.d₀ - hiK) (sh - loK))
    (fun n hn ↦ hJ n (by simp only [Finset.mem_Icc, not_and_or, not_le] at hn; omega))
  have hJ1 : Module.Free ℤ (homDualBimodule T).rightModule.M := free_int_congr _ _ hJfree.1
  have hJ2 : Module.Finite ℤ (homDualBimodule T).rightModule.M := finite_int_congr _ _ hJfree.2
  have hSq := sqz_free_finite S.D.toDGA (homDualBimodule T)
  have hDd : IsSupportedIn S.D.toDGA d := ⟨fun n hn ↦ hD.grading_eq_bot n (by omega)⟩
  have hSqd : IsSupportedIn (squareZeroExt S.D.toDGA (homDualBimodule T)) d :=
    isSupportedIn_sqz S.D.toDGA (homDualBimodule T) (fun n hn ↦ hJ n (by omega))
  have hPd : LineAlg.IsSupportedInMod (U 0) d := by
    refine ⟨fun n hn ↦ shift_grading_eq_bot _ _ _ ?_⟩
    rcases hn with hn | hn
    · exact hYb _ (Or.inl (by push_cast; omega))
    · exact S.markTop 0 _ (by push_cast; omega)
  have hRat := S.rational.shift m sh
  have hPrime := fun (p : ℕ) [Fact p.Prime] ↦ (S.prime p).shift m sh
  let I : IntegralReturningOrbit :=
    { D := S.D
      d := d
      T := T
      kernelCell := hT
      extensionFree := hSq.1
      extensionFinite := hSq.2
      P := U 0
      markCell := (S.markCell 0).shift _
      supJ := sh - loK
      infP := lo₀ - m
      supP := S.top - m
      gap := by omega
      separation := by omega
      idealTop := fun n hn ↦ hJ n (Or.inr hn)
      markBottom := fun n hn ↦ shift_grading_eq_bot _ _ _ (hYb _ (Or.inl (by push_cast; omega)))
      markTop := fun n hn ↦ shift_grading_eq_bot _ _ _ (S.markTop 0 _ (by push_cast; omega))
      rational := O.toFieldReturningOrbit' ℚ bcQuasi_rat hT ((S.markCell 0).shift _)
        hRat.nonzero (fun n ↦ isDedekindFinite_fMark ℚ S.D ((S.markCell n).shift _)) hRat.self hRat.laterToFirst
      prime := fun p _ ↦ O.toFieldReturningOrbit' (ZMod p) (bcQuasi_zmod p) hT
        ((S.markCell 0).shift _) (hPrime p).nonzero
        (fun n ↦ isDedekindFinite_fMark (ZMod p) S.D ((S.markCell n).shift _)) (hPrime p).self
        (hPrime p).laterToFirst }
  exact ⟨I, show sh - loK < lo₀ - m by omega, hP _⟩

end Assembly

end IntegralARC.Kernel
