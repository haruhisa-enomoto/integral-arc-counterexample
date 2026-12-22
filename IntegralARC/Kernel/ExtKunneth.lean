module

public import IntegralARC.Lift.ExteriorProduct
public import IntegralARC.Lift.RegradeDerived
public import IntegralARC.Kernel.IdempotentCorner

/-! # Exterior products with a bounded projective module

If `N` is acyclic and `V` is bounded and projective over `R`, then `N ⊠ V` is acyclic
(`acyclic_dgExtModule_left`). The proof kills a cocycle one `V`-degree at a time, from the
bottom: the lowest component is a cocycle of `N ⊗ Vᶜ`, a summand of a sum of copies of `N`,
hence a coboundary. So the derived exterior product with such `V` is the underived one
(`nonempty_dgExtLeftFunctor_obj_iso`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra
open scoped TensorProduct DirectSum

variable {R : Type} [CommRing R]

section GradedProjection

variable {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A)

/-- The projection onto the degree-`q` piece. -/
def gproj (q : ℤ) : M.M →ₗ[R] M.M :=
  (M.grading q).subtype ∘ₗ (DirectSum.component R ℤ (fun i ↦ M.grading i) q) ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

theorem gproj_apply (q : ℤ) (x : M.M) :
    gproj M q x = (DirectSum.decompose M.grading x q : M.M) := rfl

theorem gproj_mem (q : ℤ) (x : M.M) : gproj M q x ∈ M.grading q :=
  (DirectSum.decompose M.grading x q).2

theorem gproj_of_mem {p : ℤ} {x : M.M} (hx : x ∈ M.grading p) (q : ℤ) :
    gproj M q x = if p = q then x else 0 := by
  rw [gproj_apply]
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same M.grading hx
  · exact DirectSum.decompose_of_mem_ne M.grading hx h

theorem gproj_gproj (q : ℤ) (x : M.M) : gproj M q (gproj M q x) = gproj M q x := by
  rw [gproj_of_mem M (gproj_mem M q x), ite_eq_left rfl]

theorem gproj_d (q : ℤ) (x : M.M) : gproj M (q + 1) (M.d x) = M.d (gproj M q x) := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | @homogeneous p x =>
    rw [gproj_of_mem M (M.d_mem p x.1 x.2), gproj_of_mem M x.2]
    by_cases h : p = q
    · rw [ite_eq_left (by rw [h]), ite_eq_left h]
    · rw [ite_eq_right (by omega), ite_eq_right h, map_zero]

theorem gproj_eq_zero {q : ℤ} (h : M.grading q = ⊥) (x : M.M) : gproj M q x = 0 := by
  have := gproj_mem M q x
  rwa [h, Submodule.mem_bot] at this

theorem sum_gproj (S : Finset ℤ) (h : ∀ q ∉ S, M.grading q = ⊥) (x : M.M) :
    ∑ q ∈ S, gproj M q x = x := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose M.grading x]
  refine (Finset.sum_subset (fun q hq ↦ ?_) (fun q _ hq ↦ ?_)).symm
  · by_contra hS
    have hz := gproj_eq_zero M (h q hS) x
    rw [gproj_apply] at hz
    exact (DFinsupp.mem_support_iff.mp hq) (Subtype.ext hz)
  · rw [DFinsupp.notMem_support_iff] at hq
    rw [gproj_apply, hq, ZeroMemClass.coe_zero]

end GradedProjection

section Kunneth

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}
  (N : DifferentialGradedModule.{0, 0, 0} A₁) (V : DifferentialGradedModule.{0, 0, 0} A₂)

/-- The projection onto `V`-degree `q`. -/
def vproj (q : ℤ) : N.M ⊗[R] V.M →ₗ[R] N.M ⊗[R] V.M := TensorProduct.map LinearMap.id (gproj V q)

/-- The projection onto bidegree `(p, q)`. -/
def bproj (p q : ℤ) : N.M ⊗[R] V.M →ₗ[R] N.M ⊗[R] V.M := TensorProduct.map (gproj N p) (gproj V q)

/-- The differential of the left factor. -/
def dleft : N.M ⊗[R] V.M →ₗ[R] N.M ⊗[R] V.M := TensorProduct.map N.d LinearMap.id

/-- The differential of the right factor, with the Koszul sign. -/
def dright : N.M ⊗[R] V.M →ₗ[R] N.M ⊗[R] V.M := TensorProduct.map (koszulPower N 1) V.d

theorem dgExtDifferential_eq : dgExtDifferential N V = dleft N V + dright N V := rfl

theorem vproj_dgExtDifferential (q : ℤ) (z : N.M ⊗[R] V.M) :
    vproj N V q (dgExtDifferential N V z) =
      dleft N V (vproj N V q z) + dright N V (vproj N V (q - 1) z) := by
  have h : vproj N V q ∘ₗ dgExtDifferential N V =
      dleft N V ∘ₗ vproj N V q + dright N V ∘ₗ vproj N V (q - 1) := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, dgExtDifferential, vproj, dleft, dright,
      TensorProduct.map_tmul, LinearMap.id_apply, map_add]
    congr 1
    have := gproj_d V (q - 1) y
    rw [sub_add_cancel] at this
    rw [this]
  exact LinearMap.congr_fun h z

theorem vproj_of_mem {m : ℤ} {z : N.M ⊗[R] V.M} (hz : z ∈ dgExtGrading N V m) (q : ℤ) :
    vproj N V q z = bproj N V (m - q) q z := by
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
    rw [map_add, map_add, hu, hv]) (fun c u _ hu ↦ by rw [map_smul, map_smul, hu]) hz
  rintro _ ⟨p, q', x, y, hx, hy, hpq, rfl⟩
  simp only [vproj, bproj, TensorProduct.map_tmul, LinearMap.id_apply, gproj_of_mem N hx,
    gproj_of_mem V hy]
  by_cases h : q' = q
  · rw [ite_eq_left h, ite_eq_left (by omega)]
  · rw [ite_eq_right h, TensorProduct.tmul_zero, TensorProduct.tmul_zero]

theorem bproj_bproj (p q : ℤ) (z : N.M ⊗[R] V.M) :
    bproj N V p q (bproj N V p q z) = bproj N V p q z := by
  have h : bproj N V p q ∘ₗ bproj N V p q = bproj N V p q := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [LinearMap.comp_apply, bproj, TensorProduct.map_tmul, gproj_gproj]
  exact LinearMap.congr_fun h z

theorem vproj_bproj (p q : ℤ) (z : N.M ⊗[R] V.M) :
    vproj N V q (bproj N V p q z) = bproj N V p q z := by
  have h : vproj N V q ∘ₗ bproj N V p q = bproj N V p q := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [LinearMap.comp_apply, vproj, bproj, TensorProduct.map_tmul, gproj_gproj,
      LinearMap.id_apply]
  exact LinearMap.congr_fun h z

/-- The component of `V` of degree `c`, as a linear map onto the piece. -/
def vcomp (c : ℤ) : V.M →ₗ[R] V.grading c :=
  (DirectSum.component R ℤ (fun i ↦ V.grading i) c) ∘ₗ
    (DirectSum.decomposeLinearEquiv V.grading).toLinearMap

theorem vcomp_coe (c : ℤ) (y : V.M) : (vcomp V c y : V.M) = gproj V c y := rfl

theorem vcomp_subtype (c : ℤ) (y : V.grading c) : vcomp V c (y : V.M) = y := by
  apply Subtype.ext
  rw [vcomp_coe, gproj_of_mem V y.2, ite_eq_left rfl]

/-- The graded pieces of a projective graded module are projective. -/
theorem projective_grading [Module.Projective R V.M] (c : ℤ) : Module.Projective R (V.grading c) :=
  Module.Projective.of_split (V.grading c).subtype (vcomp V c)
    (LinearMap.ext fun y ↦ vcomp_subtype V c y)

/-- **The bottom component of a left cocycle is a left coboundary.** -/
theorem exists_dleft_eq (hN : N.toCochainComplex.Acyclic) (p c : ℤ)
    [Module.Projective R (V.grading c)] (w : N.M ⊗[R] V.M) (hw : bproj N V p c w = w)
    (hdw : dleft N V w = 0) :
    ∃ u ∈ dgExtGrading N V (p - 1 + c), dleft N V u = w ∧
      ∀ q, vproj N V q u = if q = c then u else 0 := by
  classical
  obtain ⟨sp, hsp⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R (V.grading c))
  let P := V.grading c
  let β := Finsupp.basisSingleOne (R := R) (ι := P)
  let E := TensorProduct.equivFinsuppOfBasisRight (M := N.M) β
  let ρ : N.M ⊗[R] V.M →ₗ[R] N.M ⊗[R] (P →₀ R) := LinearMap.lTensor N.M (sp ∘ₗ vcomp V c)
  let ι : N.M ⊗[R] (P →₀ R) →ₗ[R] N.M ⊗[R] V.M :=
    LinearMap.lTensor N.M (P.subtype ∘ₗ Finsupp.linearCombination R id)
  have hιρ : ∀ z, ι (ρ z) = vproj N V c z := by
    intro z
    have h : ι ∘ₗ ρ = vproj N V c := by
      refine TensorProduct.ext' fun x y ↦ ?_
      have h1 := LinearMap.congr_fun hsp (vcomp V c y)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
      simp only [LinearMap.comp_apply, ι, ρ, vproj, LinearMap.lTensor_tmul, TensorProduct.map_tmul,
        LinearMap.id_apply, Submodule.subtype_apply, h1, vcomp_coe]
    exact LinearMap.congr_fun h z
  have hnat : ∀ (φ : N.M →ₗ[R] N.M) (z : N.M ⊗[R] (P →₀ R)),
      E (LinearMap.rTensor (P →₀ R) φ z) = Finsupp.mapRange φ (map_zero φ) (E z) := by
    intro φ z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, Finsupp.mapRange_add (map_add φ)]
    | tmul x y =>
      rw [LinearMap.rTensor_tmul]
      ext i
      simp only [E, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, Finsupp.mapRange_apply,
        map_smul]
  have hρnat : ∀ (φ : N.M →ₗ[R] N.M) (z : N.M ⊗[R] V.M),
      ρ (TensorProduct.map φ LinearMap.id z) = LinearMap.rTensor (P →₀ R) φ (ρ z) := by
    intro φ z
    have h : ρ ∘ₗ TensorProduct.map φ LinearMap.id = LinearMap.rTensor (P →₀ R) φ ∘ₗ ρ := by
      refine TensorProduct.ext' fun x y ↦ ?_
      simp [ρ]
    exact LinearMap.congr_fun h z
  have hρb : ρ (bproj N V p c w) = LinearMap.rTensor (P →₀ R) (gproj N p) (ρ w) := by
    have h : ρ ∘ₗ bproj N V p c = LinearMap.rTensor (P →₀ R) (gproj N p) ∘ₗ ρ := by
      refine TensorProduct.ext' fun x y ↦ ?_
      simp only [LinearMap.comp_apply, ρ, bproj, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul]
      congr 2
      apply Subtype.ext
      rw [vcomp_coe, vcomp_coe, gproj_gproj]
    exact LinearMap.congr_fun h w
  let f := E (ρ w)
  have hfdeg : ∀ i, f i ∈ N.grading p := by
    intro i
    have h1 : f = Finsupp.mapRange (gproj N p) (map_zero _) f := by
      change E (ρ w) = _
      conv_lhs => rw [← hw, hρb, hnat]
    rw [h1, Finsupp.mapRange_apply]
    exact gproj_mem N p _
  have hfd : ∀ i, N.d (f i) = 0 := by
    intro i
    have h1 : Finsupp.mapRange N.d (map_zero _) f = 0 := by
      change Finsupp.mapRange N.d (map_zero _) (E (ρ w)) = 0
      rw [← hnat, ← hρnat]
      change E (ρ (dleft N V w)) = 0
      rw [hdw, map_zero, map_zero]
    have h2 := congrArg (fun g : _ →₀ N.M ↦ g i) h1
    simpa only [Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply] using h2
  have hex : ∀ i, ∃ g ∈ N.grading (p - 1), N.d g = f i := by
    intro i
    refine (FiniteDirectedDGA.acyclic_iff_exists_d_eq N).mp hN (p - 1) (f i) ?_ (hfd i)
    rw [sub_add_cancel]
    exact hfdeg i
  choose g hg hgd using hex
  let u : N.M ⊗[R] V.M := ∑ i ∈ f.support, g i ⊗ₜ[R] (i : V.M)
  refine ⟨u, ?_, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ ↦ dgExtTmul_mem N V (hg i) i.2
  · have hw' : w = ι (E.symm f) := by
      rw [LinearEquiv.symm_apply_apply, hιρ, ← hw, vproj_bproj, hw]
    rw [hw', TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dleft, ι, β, TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
      LinearMap.comp_apply, Finsupp.coe_basisSingleOne, Finsupp.linearCombination_single, one_smul,
      id, Submodule.subtype_apply, hgd]
  · intro q
    by_cases h : q = c
    · subst h
      rw [ite_eq_left rfl]
      simp only [u, map_sum, vproj, TensorProduct.map_tmul, LinearMap.id_apply,
        gproj_of_mem V (Subtype.prop _), ite_true]
    · rw [ite_eq_right h]
      simp only [u, map_sum, vproj, TensorProduct.map_tmul, LinearMap.id_apply,
        gproj_of_mem V (Subtype.prop _), ite_eq_right (fun h' : c = q ↦ h h'.symm),
        TensorProduct.tmul_zero, Finset.sum_const_zero]

/-- **Künneth vanishing.** An acyclic module tensored with a bounded projective module is
acyclic. -/
theorem acyclic_dgExtModule_left (hN : N.toCochainComplex.Acyclic)
    [Module.Projective R V.M] (a b : ℤ)
    (hbdd : ∀ q, q < a ∨ b < q → V.grading q = ⊥) :
    (dgExtModule N V).toCochainComplex.Acyclic := by
  classical
  rw [FiniteDirectedDGA.acyclic_iff_exists_d_eq]
  intro m
  -- normalize so that `a ≤ b + 1`
  set a' := min a (b + 1) with ha'
  have hbdd' : ∀ q, q < a' ∨ b < q → V.grading q = ⊥ := by
    intro q hq
    rcases hq with hq | hq
    · exact hbdd q (Or.inl (lt_of_lt_of_le hq (min_le_left _ _)))
    · exact hbdd q (Or.inr hq)
  have hsum : ∀ z : N.M ⊗[R] V.M, ∑ q ∈ Finset.Icc a' b, vproj N V q z = z := by
    intro z
    have hout : ∀ q ∉ Finset.Icc a' b, V.grading q = ⊥ := by
      intro q hq
      rw [Finset.mem_Icc] at hq
      exact hbdd' q (by omega)
    have h : ∑ q ∈ Finset.Icc a' b, vproj N V q = LinearMap.id := by
      refine TensorProduct.ext' fun x y ↦ ?_
      rw [LinearMap.sum_apply]
      simp only [vproj, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [← TensorProduct.tmul_sum, sum_gproj V _ hout]
    have := LinearMap.congr_fun h z
    rwa [LinearMap.sum_apply] at this
  -- the inductive statement
  have key : ∀ n : ℕ, ∀ c : ℤ, c = b + 1 - n → ∀ z : N.M ⊗[R] V.M,
      z ∈ dgExtGrading N V (m + 1) → dgExtDifferential N V z = 0 →
      (∀ q < c, vproj N V q z = 0) → ∃ y ∈ dgExtGrading N V m, dgExtDifferential N V y = z := by
    intro n
    induction n with
    | zero =>
      intro c hc z _ _ hq
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [map_zero, ← hsum z]
      refine (Finset.sum_eq_zero fun q hq' ↦ hq q ?_).symm
      rw [Finset.mem_Icc] at hq'
      omega
    | succ n ih =>
      intro c hc z hz hdz hq
      let w := vproj N V c z
      have hw : bproj N V (m + 1 - c) c w = w := by
        change bproj N V (m + 1 - c) c (vproj N V c z) = vproj N V c z
        rw [vproj_of_mem N V hz, bproj_bproj]
      have hdw : dleft N V w = 0 := by
        have h1 := vproj_dgExtDifferential N V c z
        rw [hdz, map_zero, hq (c - 1) (by omega), map_zero, add_zero] at h1
        exact h1.symm
      have := projective_grading V c
      obtain ⟨u, hu, hdu, hvu⟩ := exists_dleft_eq N V hN (m + 1 - c) c w hw hdw
      have hu' : u ∈ dgExtGrading N V m := by
        rwa [show m + 1 - c - 1 + c = m by ring] at hu
      have hDu := dgExtDifferential_mem N V m u hu'
      obtain ⟨y', hy', hdy'⟩ := ih (c + 1) (by omega) (z - dgExtDifferential N V u)
        (Submodule.sub_mem _ hz hDu)
        (by
          rw [map_sub, sub_eq_zero, hdz]
          exact (LinearMap.congr_fun (dgExtDifferential_comp_self N V) u).symm)
        (by
          intro q hqc
          rw [map_sub, vproj_dgExtDifferential, hvu q, hvu (q - 1),
            ite_eq_right (show q - 1 ≠ c by omega), map_zero, add_zero]
          rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hqc) with hlt | heq
          · rw [hq q hlt, ite_eq_right (show q ≠ c by omega), map_zero, sub_zero]
          · subst heq
            rw [ite_eq_left rfl, hdu, sub_self])
      refine ⟨y' + u, Submodule.add_mem _ hy' hu', ?_⟩
      rw [map_add, hdy', sub_add_cancel]
  intro z hz hdz
  have ha'b : a' ≤ b + 1 := min_le_right _ _
  refine key (b + 1 - a').toNat a' (by omega) z hz hdz (fun q hq ↦ ?_)
  have h0 : ∀ y, gproj V q y = 0 := gproj_eq_zero V (hbdd' q (Or.inl hq))
  have h : vproj N V q = 0 := by
    refine TensorProduct.ext' fun x y ↦ ?_
    simp [vproj, h0]
  exact LinearMap.congr_fun h z

end Kunneth

section Derived

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

open CategoryTheory.Limits

/-- A DG module vanishes in the derived category iff it is acyclic. -/
theorem isZero_dQ_iff {A : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A) :
    IsZero (UpperIdem.dQ X) ↔ X.toCochainComplex.Acyclic :=
  Iff.of_eq (congrArg (fun P : ObjectProperty (HomotopyCategory A) ↦ P ((toHomotopyCategory A).obj X))
    (localization_kernel_eq_acyclic' A))

/-- A morphism is a quasi-isomorphism iff its cone vanishes in the derived category. -/
theorem isIso_Q_map_iff_isZero_cone {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} A} (f : K ⟶ L) :
    IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map f)) ↔
      IsZero (UpperIdem.dQ (coneModule f)) :=
  (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
    ((quasiIsomorphisms' A).Q.map_distinguished _ (mappingConeTriangle_mem_distTriang f))).symm

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}

/-- Exterior product with a bounded projective module preserves quasi-isomorphisms. -/
theorem isIso_Q_map_dgExtMap_left {K L : DifferentialGradedModule.{0, 0, 0} A₁} (f : K ⟶ L)
    (hf : IsIso ((quasiIsomorphisms' A₁).Q.map ((toHomotopyCategory A₁).map f)))
    (V : DifferentialGradedModule.{0, 0, 0} A₂) [Module.Projective R V.M] (a b : ℤ)
    (hbdd : ∀ q, q < a ∨ b < q → V.grading q = ⊥) :
    IsIso ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map
      ((toHomotopyCategory (tensorProduct A₁ A₂)).map (dgExtMap f (𝟙 V)))) := by
  rw [isIso_Q_map_iff_isZero_cone]
  have h1 : (coneModule f).toCochainComplex.Acyclic :=
    (isZero_dQ_iff _).mp ((isIso_Q_map_iff_isZero_cone f).mp hf)
  have h2 := (isZero_dQ_iff _).mpr (acyclic_dgExtModule_left (coneModule f) V h1 a b hbdd)
  exact h2.of_iso ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.mapIso
    ((toHomotopyCategory (tensorProduct A₁ A₂)).mapIso (dgExtModule_cone_left_iso f V))).symm

/-- **The derived exterior product with a bounded projective module is the underived
one.** -/
theorem nonempty_dgExtLeftFunctor_obj_iso (N : DifferentialGradedModule.{0, 0, 0} A₁)
    (V : DifferentialGradedModule.{0, 0, 0} A₂) [Module.Projective R V.M] (a b : ℤ)
    (hbdd : ∀ q, q < a ∨ b < q → V.grading q = ⊥) :
    Nonempty ((dgExtLeftFunctor A₁ V).obj ((toDerivedCategory' A₁).obj N) ≅
      (toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule N V)) := by
  obtain ⟨P, hP, s, hs⟩ := exists_quasiIso_leftOrthogonal_acyclic_homotopy A₁
    ((toHomotopyCategory A₁).obj N)
  obtain ⟨s', rfl⟩ := (toHomotopyCategory A₁).map_surjective s
  have hs' : IsIso ((quasiIsomorphisms' A₁).Q.map ((toHomotopyCategory A₁).map s')) :=
    Localization.inverts (quasiIsomorphisms' A₁).Q (quasiIsomorphisms' A₁) _ hs
  have ht := isIso_Q_map_dgExtMap_left s' hs' V a b hbdd
  exact ⟨((dgExtLeftFunctor A₁ V).mapIso (@asIso _ _ _ _ _ hs')).symm ≪≫
    derivedTensor_dgExtLeftBimodule_iso hP V ≪≫ @asIso _ _ _ _ _ ht⟩

end Derived

section Swap

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}

/-- The swap isomorphism on homogeneous pure tensors. -/
theorem swap_hom_tmul (M₁ : DifferentialGradedModule.{0, 0, 0} A₁)
    (M₂ : DifferentialGradedModule.{0, 0, 0} A₂) {p q : ℤ} (m₁ : M₁.grading p) (m₂ : M₂.grading q) :
    (dgExtModule_swap_iso M₁ M₂).hom.toFun ((m₁ : M₁.M) ⊗ₜ[R] (m₂ : M₂.M)) =
      ((p * q).negOnePow : ℤ) • ((m₂ : M₂.M) ⊗ₜ[R] (m₁ : M₁.M)) := by
  unfold dgExtModule_swap_iso
  dsimp only
  erw [TensorProduct.lift.tmul]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    DirectSum.decomposeLinearEquiv_apply_coe, DirectSum.toModule_lof, LinearMap.coe_mk,
    AddHom.coe_mk, koszulPower_apply_coe, ← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul']
  rw [Int.cast_smul_eq_zsmul]

/-- The swap isomorphism is natural. -/
theorem swap_hom_natural {X Y : DifferentialGradedModule.{0, 0, 0} A₂}
    (L : DifferentialGradedModule.{0, 0, 0} A₁) (q : X ⟶ Y) :
    dgExtMap (𝟙 L) q ≫ (dgExtModule_swap_iso L Y).hom =
      (dgExtModule_swap_iso L X).hom ≫ (restrictScalarsFunctor (tensorSwap A₁ A₂)).map
        (dgExtMap q (𝟙 L)) := by
  let f₁ : L.M ⊗[R] X.M →ₗ[R] Y.M ⊗[R] L.M :=
    (dgExtModule_swap_iso L Y).hom.toFun ∘ₗ TensorProduct.map LinearMap.id q.toFun
  let f₂ : L.M ⊗[R] X.M →ₗ[R] Y.M ⊗[R] L.M :=
    TensorProduct.map q.toFun LinearMap.id ∘ₗ (dgExtModule_swap_iso L X).hom.toFun
  have key : f₁ = f₂ := by
    refine TensorProduct.ext' fun m₁ m₂ ↦ ?_
    induction m₁ using DirectSum.Decomposition.inductionOn L.grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | @homogeneous p m₁ =>
      induction m₂ using DirectSum.Decomposition.inductionOn X.grading with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
      | @homogeneous r m₂ =>
        have hq : q.toFun m₂.1 ∈ Y.grading r := q.map_grading r m₂.1 m₂.2
        change (dgExtModule_swap_iso L Y).hom.toFun (TensorProduct.map LinearMap.id q.toFun
            (m₁.1 ⊗ₜ[R] m₂.1)) =
          TensorProduct.map q.toFun LinearMap.id ((dgExtModule_swap_iso L X).hom.toFun
            (m₁.1 ⊗ₜ[R] m₂.1))
        have e1 : (TensorProduct.map LinearMap.id q.toFun (m₁.1 ⊗ₜ[R] m₂.1) : L.M ⊗[R] Y.M) =
            m₁.1 ⊗ₜ[R] q.toFun m₂.1 := TensorProduct.map_tmul _ _ _ _
        have e2 : TensorProduct.map q.toFun (LinearMap.id : L.M →ₗ[R] L.M)
            ((((p * r).negOnePow : ℤ)) • (m₂.1 ⊗ₜ[R] m₁.1)) =
            ((p * r).negOnePow : ℤ) • (q.toFun m₂.1 ⊗ₜ[R] m₁.1) := by
          rw [map_zsmul, TensorProduct.map_tmul, LinearMap.id_apply]
        rw [e1, swap_hom_tmul L X m₁ m₂]
        exact (swap_hom_tmul L Y ⟨_, m₁.2⟩ ⟨_, hq⟩).trans e2.symm
  exact DifferentialGradedModule.Hom.ext key


end Swap

section DerivedRight

variable {A₁ A₂ : DifferentialGradedAlgebra.{0, 0} R}

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- Exterior product with a bounded projective module on the left preserves
quasi-isomorphisms. -/
theorem isIso_Q_map_dgExtMap_right (L : DifferentialGradedModule.{0, 0, 0} A₁)
    [Module.Projective R L.M] (a b : ℤ) (hbdd : ∀ q, q < a ∨ b < q → L.grading q = ⊥)
    {X Y : DifferentialGradedModule.{0, 0, 0} A₂} (q : X ⟶ Y)
    (hq : IsIso ((quasiIsomorphisms' A₂).Q.map ((toHomotopyCategory A₂).map q))) :
    IsIso ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map
      ((toHomotopyCategory (tensorProduct A₁ A₂)).map (dgExtMap (𝟙 L) q))) := by
  have h1 := isIso_Q_map_dgExtMap_left q hq L a b hbdd
  have h2 : IsIso ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map
      ((toHomotopyCategory (tensorProduct A₁ A₂)).map
        ((restrictScalarsFunctor (tensorSwap A₁ A₂)).map (dgExtMap q (𝟙 L))))) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr
      ((isIso_q_map_toHomotopyCategory_map_iff (tensorProduct A₂ A₁) (dgExtMap q (𝟙 L))).mp h1)
  have h3 : IsIso ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map
      ((toHomotopyCategory (tensorProduct A₁ A₂)).map
        (dgExtMap (𝟙 L) q ≫ (dgExtModule_swap_iso L Y).hom))) := by
    rw [swap_hom_natural]
    erw [(toHomotopyCategory (tensorProduct A₁ A₂)).map_comp,
      (quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map_comp]
    exact IsIso.comp_isIso' ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.mapIso
      ((toHomotopyCategory (tensorProduct A₁ A₂)).mapIso (dgExtModule_swap_iso L X))).isIso_hom h2
  rw [(toHomotopyCategory (tensorProduct A₁ A₂)).map_comp,
    (quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map_comp] at h3
  have := ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.mapIso
      ((toHomotopyCategory (tensorProduct A₁ A₂)).mapIso (dgExtModule_swap_iso L Y))).isIso_hom
  exact IsIso.of_isIso_comp_right _ ((quasiIsomorphisms' (tensorProduct A₁ A₂)).Q.map
      ((toHomotopyCategory (tensorProduct A₁ A₂)).map (dgExtModule_swap_iso L Y).hom))

/-- **The derived exterior product with a bounded projective module on the left is the
underived one.** -/
theorem nonempty_dgExtRightFunctor_obj_iso (L : DifferentialGradedModule.{0, 0, 0} A₁)
    [Module.Projective R L.M] (a b : ℤ) (hbdd : ∀ q, q < a ∨ b < q → L.grading q = ⊥)
    (V : DifferentialGradedModule.{0, 0, 0} A₂) :
    Nonempty ((dgExtRightFunctor L A₂).obj ((toDerivedCategory' A₂).obj V) ≅
      (toDerivedCategory' (tensorProduct A₁ A₂)).obj (dgExtModule L V)) := by
  obtain ⟨P, hP, s, hs⟩ := exists_quasiIso_leftOrthogonal_acyclic_homotopy A₂
    ((toHomotopyCategory A₂).obj V)
  obtain ⟨s', rfl⟩ := (toHomotopyCategory A₂).map_surjective s
  have hs' : IsIso ((quasiIsomorphisms' A₂).Q.map ((toHomotopyCategory A₂).map s')) :=
    Localization.inverts (quasiIsomorphisms' A₂).Q (quasiIsomorphisms' A₂) _ hs
  have ht := isIso_Q_map_dgExtMap_right L a b hbdd s' hs'
  exact ⟨((dgExtRightFunctor L A₂).mapIso (@asIso _ _ _ _ _ hs')).symm ≪≫
    derivedTensor_dgExtRightBimodule_iso L hP ≪≫ @asIso _ _ _ _ _ ht⟩

end DerivedRight

end IntegralARC.Kernel
