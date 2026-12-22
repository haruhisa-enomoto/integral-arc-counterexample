module

public import IntegralARC.Lift.FiniteDirected
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.Shift
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign

/-! # Derived maps under even vertex regrading

The regrading functor of `Lift/FiniteDirected.lean` keeps underlying modules and maps.
It preserves and reflects homotopies and acyclicity, commutes with shifts, and so
identifies derived maps out of homotopically projective modules.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift.FiniteDirectedDGA

open CategoryTheory DifferentialGradedModule

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

local instance (priority := high) dgModModuleHighRD {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

variable {R : Type 0} [CommRing R] (A : FiniteDirectedDGA R) (s : Fin A.numVertices → ℤ)

section Basic

variable {A s}

theorem op_idem_smul_mem {M : DifferentialGradedModule.{0, 0, 0} A.toDGA} {n : ℤ} {x : M.M}
    (hx : x ∈ M.grading n) (i : Fin A.numVertices) :
    MulOpposite.op (A.idem i) • x ∈ M.grading n := by
  simpa [add_zero] using M.smul_mem n 0 x (A.idem i) hx (A.idem_deg0 i)

theorem sum_op_idem_smul {M : DifferentialGradedModule.{0, 0, 0} A.toDGA} (x : M.M) :
    ∑ i : Fin A.numVertices, MulOpposite.op (A.idem i) • x = x := by
  rw [← Finset.sum_smul]
  have hsum : ∑ i : Fin A.numVertices, MulOpposite.op (A.idem i) =
      MulOpposite.op (1 : A.toDGA.A) := by
    change ∑ i : Fin A.numVertices, MulOpposite.opAddEquiv (A.idem i) = MulOpposite.opAddEquiv 1
    rw [← map_sum, A.sum_idem]
  rw [hsum, MulOpposite.op_one, one_smul]

theorem op_idem_smul_op_idem_smul {M : DifferentialGradedModule.{0, 0, 0} A.toDGA} (x : M.M)
    (i j : Fin A.numVertices) :
    MulOpposite.op (A.idem j) • MulOpposite.op (A.idem i) • x =
      if i = j then MulOpposite.op (A.idem i) • x else 0 := by
  rw [← mul_smul, ← MulOpposite.op_mul, A.idem_mul]
  split_ifs <;> simp

theorem d_op_idem_smul' {M : DifferentialGradedModule.{0, 0, 0} A.toDGA} (x : M.M)
    (i : Fin A.numVertices) :
    M.d (MulOpposite.op (A.idem i) • x) = MulOpposite.op (A.idem i) • M.d x := by
  induction x using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp [smul_zero, map_zero]
  | add y₁ y₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  | @homogeneous p y =>
    rw [M.leibniz p 0 y.1 (A.idem i) y.2 (A.idem_deg0 i), A.idem_d,
      MulOpposite.op_zero, zero_smul, zsmul_zero, add_zero]

/-- Membership in the regraded grading. -/
theorem mem_regradeEvenMod_grading {M : DifferentialGradedModule.{0, 0, 0} A.toDGA} {n : ℤ}
    {x : M.M} :
    x ∈ (A.regradeEvenMod s M).grading n ↔
      ∀ i, MulOpposite.op (A.idem i) • x ∈ M.grading (n - 2 * s i) := Iff.rfl

/-- An element of `M` of degree `n` splits into vertex pieces of regraded degrees `n + 2 s i`. -/
theorem op_idem_smul_mem_regrade {M : DifferentialGradedModule.{0, 0, 0} A.toDGA} {n : ℤ}
    {x : M.M} (hx : x ∈ M.grading n) (i : Fin A.numVertices) :
    MulOpposite.op (A.idem i) • x ∈ (A.regradeEvenMod s M).grading (n + 2 * s i) := by
  apply A.mem_regradeEvenModGrading_of_idem s M i
  simpa using hx

/-- The vertex pieces of a regraded element of degree `n` have degree `n - 2 s i`. -/
theorem op_idem_smul_mem_of_regrade {M : DifferentialGradedModule.{0, 0, 0} A.toDGA} {n : ℤ}
    {x : M.M} (hx : x ∈ (A.regradeEvenMod s M).grading n) (i : Fin A.numVertices) :
    MulOpposite.op (A.idem i) • x ∈ M.grading (n - 2 * s i) := hx i

end Basic

/-! ### Elementwise acyclicity -/

attribute [local implicit_reducible] toCochainComplex gradedDifferential in
/-- A DG module is acyclic when every homogeneous cocycle is a coboundary. -/
theorem acyclic_of_exists_d_eq {B : DifferentialGradedAlgebra.{0, 0} R}
    {N : DifferentialGradedModule.{0, 0, 0} B}
    (h : ∀ (m : ℤ) (x : N.M), x ∈ N.grading (m + 1) → N.d x = 0 → ∃ y ∈ N.grading m, N.d y = x) :
    N.toCochainComplex.Acyclic := by
  intro k
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by ring⟩
  rw [HomologicalComplex.exactAt_iff' _ m (m + 1) (m + 1 + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  simp only [HomologicalComplex.shortComplexFunctor'_obj_f,
    HomologicalComplex.shortComplexFunctor'_obj_g,
    N.toCochainComplex_d m, N.toCochainComplex_d (m + 1)]
  intro x hx
  let x' : N.grading (m + 1) := x
  obtain ⟨y, hy, hyd⟩ := h m x'.1 x'.2 (congrArg Subtype.val hx)
  exact ⟨⟨y, hy⟩, Subtype.ext hyd⟩

theorem acyclic_iff_exists_d_eq {B : DifferentialGradedAlgebra.{0, 0} R}
    (N : DifferentialGradedModule.{0, 0, 0} B) :
    N.toCochainComplex.Acyclic ↔
      ∀ (m : ℤ) (x : N.M), x ∈ N.grading (m + 1) → N.d x = 0 → ∃ y ∈ N.grading m, N.d y = x :=
  ⟨fun h m x hx hdx ↦ exists_d_eq_of_acyclic h m x hx hdx, acyclic_of_exists_d_eq⟩

variable {A s} in
/-- Regrading preserves acyclicity. -/
theorem acyclic_regradeEvenMod {M : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hM : M.toCochainComplex.Acyclic) : (A.regradeEvenMod s M).toCochainComplex.Acyclic := by
  rw [acyclic_iff_exists_d_eq] at hM ⊢
  intro m x' hx hdx
  let x : M.M := x'
  have hpiece : ∀ i : Fin A.numVertices, ∃ y ∈ M.grading (m - 2 * s i),
      M.d y = MulOpposite.op (A.idem i) • x := by
    intro i
    refine hM (m - 2 * s i) _ ?_ ?_
    · have := op_idem_smul_mem_of_regrade hx i
      rwa [show m + 1 - 2 * s i = m - 2 * s i + 1 by ring] at this
    · rw [d_op_idem_smul', show M.d x = 0 from hdx, smul_zero]
  choose y hy hyd using hpiece
  refine ⟨∑ i, MulOpposite.op (A.idem i) • y i, ?_, ?_⟩
  · refine Submodule.sum_mem _ fun i _ ↦ ?_
    have h := op_idem_smul_mem_regrade (s := s) (hy i) i
    rwa [show m - 2 * s i + 2 * s i = m by ring] at h
  · change M.d (∑ i, MulOpposite.op (A.idem i) • y i) = x
    rw [map_sum]
    simp only [d_op_idem_smul', hyd, op_idem_smul_op_idem_smul, ↓reduceIte]
    exact sum_op_idem_smul x


/-! ### Maps and homotopies -/

section Maps

variable {A s}

/-- A regraded element whose vertex pieces lie in the shifted regraded degrees lies in the
original degree. -/
theorem mem_of_op_idem_smul_mem_regrade {M : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    {n : ℤ} {y : M.M}
    (h : ∀ i, MulOpposite.op (A.idem i) • y ∈ (A.regradeEvenMod s M).grading (n + 2 * s i)) :
    y ∈ M.grading n := by
  rw [← sum_op_idem_smul y]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hi := op_idem_smul_mem_of_regrade (h i) i
  simp only [op_idem_smul_op_idem_smul, ↓reduceIte] at hi
  simpa using hi

/-- A map of regraded modules is a map of the original modules. -/
def unregradeHom {M N : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (f : A.regradeEvenMod s M ⟶ A.regradeEvenMod s N) : M ⟶ N where
  toFun := f.toFun
  map_smul := f.map_smul
  map_grading n x hx := by
    let F : M.M →ₗ[R] N.M := f.toFun
    have hF : ∀ (y : M.M) (a : A.toDGA.A), F (MulOpposite.op a • y) = MulOpposite.op a • F y :=
      fun y a ↦ f.map_smul y a
    change F x ∈ N.grading n
    rw [← sum_op_idem_smul x, map_sum]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    apply mem_of_op_idem_smul_mem_regrade (s := s)
    intro j
    have hfx : F (MulOpposite.op (A.idem i) • x) ∈ (A.regradeEvenMod s N).grading (n + 2 * s i) :=
      f.map_grading (n + 2 * s i) _ (op_idem_smul_mem_regrade (s := s) hx i)
    rw [← hF, op_idem_smul_op_idem_smul]
    split_ifs with hij
    · subst hij
      exact hfx
    · rw [map_zero]
      exact Submodule.zero_mem _
  map_d := f.map_d

theorem unregradeHom_toFun {M N : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (f : A.regradeEvenMod s M ⟶ A.regradeEvenMod s N) (x : M.M) :
    (unregradeHom f).toFun x = f.toFun x := rfl

theorem regradeEvenFunctor_map_unregradeHom {M N : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (f : A.regradeEvenMod s M ⟶ A.regradeEvenMod s N) :
    (A.regradeEvenFunctor s).map (unregradeHom f) = f := rfl

/-- Homotopies transfer to the regraded modules. -/
def regradeHomotopy {M N : DifferentialGradedModule.{0, 0, 0} A.toDGA} {f g : M ⟶ N}
    (h : Homotopy f g) :
    Homotopy ((A.regradeEvenFunctor s).map f) ((A.regradeEvenFunctor s).map g) where
  toLinearMap := h.toLinearMap
  map_grading n x hx := by
    let H : M.M →ₗ[MulOpposite A.toDGA.A] N.M := h.toLinearMap
    have key : ∀ y : M.M, y ∈ (A.regradeEvenMod s M).grading n →
        H y ∈ (A.regradeEvenMod s N).grading (n - 1) := by
      intro y hy i
      rw [← H.map_smul]
      have := h.map_grading _ _ (op_idem_smul_mem_of_regrade (s := s) hy i)
      rwa [show n - 2 * s i - 1 = n - 1 - 2 * s i by ring] at this
    exact key x hx
  homotopy_eq := h.homotopy_eq

/-- Homotopies of regraded maps come from homotopies of the original maps. -/
def unregradeHomotopy {M N : DifferentialGradedModule.{0, 0, 0} A.toDGA} {f g : M ⟶ N}
    (h : Homotopy ((A.regradeEvenFunctor s).map f) ((A.regradeEvenFunctor s).map g)) :
    Homotopy f g where
  toLinearMap := h.toLinearMap
  map_grading n x hx := by
    let H : M.M →ₗ[MulOpposite A.toDGA.A] N.M := h.toLinearMap
    change H x ∈ N.grading (n - 1)
    apply mem_of_op_idem_smul_mem_regrade (s := s)
    intro i
    rw [← H.map_smul]
    have : H (MulOpposite.op (A.idem i) • x) ∈ (A.regradeEvenMod s N).grading (n + 2 * s i - 1) :=
      h.map_grading _ _ (op_idem_smul_mem_regrade (s := s) hx i)
    rwa [show n + 2 * s i - 1 = n - 1 + 2 * s i by ring] at this
  homotopy_eq := h.homotopy_eq

theorem homotopic_regrade_iff {M N : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f g : M ⟶ N) :
    Homotopic ((A.regradeEvenFunctor s).map f) ((A.regradeEvenFunctor s).map g) ↔
      Homotopic f g :=
  ⟨fun ⟨h⟩ ↦ ⟨unregradeHomotopy h⟩, fun ⟨h⟩ ↦ ⟨regradeHomotopy h⟩⟩

end Maps


/-! ### Objects -/

section Objects

variable {A s}

/-- The regraded inverse is acyclic when its source is. -/
theorem acyclic_regradeEvenInvMod {Z : DifferentialGradedModule.{0, 0, 0} (A.regradeEven s).toDGA}
    (hZ : Z.toCochainComplex.Acyclic) : (A.regradeEvenInvMod s Z).toCochainComplex.Acyclic := by
  have h := acyclic_regradeEvenMod (A := A.regradeEven s) (s := -s) hZ
  rw [acyclic_iff_exists_d_eq] at h ⊢
  exact h

/-- A regraded module is the regrading of its inverse regrading. -/
def regradeInvIso (Z : DifferentialGradedModule.{0, 0, 0} (A.regradeEven s).toDGA) :
    Z ≅ A.regradeEvenMod s (A.regradeEvenInvMod s Z) where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun n x hx ↦ by
        have key : ∀ y : Z.M, y ∈ Z.grading n →
            ∀ i j, MulOpposite.op ((A.regradeEven s).idem j) •
              MulOpposite.op ((A.regradeEven s).idem i) • y ∈
                Z.grading (n - 2 * s i - 2 * (-s j)) := by
          intro y hy i j
          rw [op_idem_smul_op_idem_smul (A := A.regradeEven s)]
          split_ifs with hij
          · subst hij
            have := op_idem_smul_mem (A := A.regradeEven s) hy i
            rwa [show n - 2 * s i - 2 * -s i = n by ring]
          · exact Submodule.zero_mem _
        exact key x hx
      map_d := rfl }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun n x hx ↦ by
        have key : ∀ y : Z.M, (∀ i j, MulOpposite.op ((A.regradeEven s).idem j) •
              MulOpposite.op ((A.regradeEven s).idem i) • y ∈
                Z.grading (n - 2 * s i - 2 * (-s j))) → y ∈ Z.grading n := by
          intro y hy
          rw [← sum_op_idem_smul (A := A.regradeEven s) y]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          have h := hy i i
          simp only [op_idem_smul_op_idem_smul (A := A.regradeEven s), ↓reduceIte] at h
          rwa [show n - 2 * s i - 2 * -s i = n by ring] at h
        exact key x hx
      map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Regrading commutes with shifts. -/
def regradeShiftIso (N : DifferentialGradedModule.{0, 0, 0} A.toDGA) (k : ℤ) :
    A.regradeEvenMod s (shift N k) ≅ shift (A.regradeEvenMod s N) k where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun n x hx ↦ by
        have key : ∀ y : N.M, (∀ i, MulOpposite.op (A.idem i) • y ∈ N.grading (n - 2 * s i + k)) →
            ∀ i, MulOpposite.op (A.idem i) • y ∈ N.grading (n + k - 2 * s i) := by
          intro y hy i
          rw [show n + k - 2 * s i = n - 2 * s i + k by ring]
          exact hy i
        exact key x hx
      map_d := rfl }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun _ _ ↦ rfl
      map_grading := fun n x hx ↦ by
        have key : ∀ y : N.M, (∀ i, MulOpposite.op (A.idem i) • y ∈ N.grading (n + k - 2 * s i)) →
            ∀ i, MulOpposite.op (A.idem i) • y ∈ N.grading (n - 2 * s i + k) := by
          intro y hy i
          rw [show n - 2 * s i + k = n + k - 2 * s i by ring]
          exact hy i
        exact key x hx
      map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

end Objects


/-! ### Homotopy categories and derived maps -/

section Derived

/-- Regrading on homotopy categories. -/
def regradeHomotopyFunctor :
    HomotopyCategory (A.toDGA) ⥤ HomotopyCategory (A.regradeEven s).toDGA :=
  CategoryTheory.Quotient.lift (homotopyRel A.toDGA)
    (A.regradeEvenFunctor s ⋙ toHomotopyCategory (A.regradeEven s).toDGA)
    (fun _ _ _ _ h ↦ CategoryTheory.Quotient.sound (homotopyRel _) ⟨regradeHomotopy h.some⟩)

theorem regradeHomotopyFunctor_map {M N : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (f : M ⟶ N) :
    (A.regradeHomotopyFunctor s).map ((toHomotopyCategory A.toDGA).map f) =
      (toHomotopyCategory (A.regradeEven s).toDGA).map ((A.regradeEvenFunctor s).map f) := rfl

instance : (A.regradeHomotopyFunctor s).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨M⟩ := X
    obtain ⟨N⟩ := Y
    induction f using Quot.inductionOn with | h f => ?_
    induction g using Quot.inductionOn with | h g => ?_
    have h' : (toHomotopyCategory (A.regradeEven s).toDGA).map ((A.regradeEvenFunctor s).map f) =
        (toHomotopyCategory (A.regradeEven s).toDGA).map ((A.regradeEvenFunctor s).map g) := h
    rw [CategoryTheory.Quotient.functor_map_eq_iff] at h'
    exact CategoryTheory.Quotient.sound (homotopyRel _) ((homotopic_regrade_iff f g).mp h')

instance : (A.regradeHomotopyFunctor s).Full where
  map_surjective {X Y} f := by
    obtain ⟨M⟩ := X
    obtain ⟨N⟩ := Y
    induction f using Quot.inductionOn with | h f => ?_
    exact ⟨(toHomotopyCategory A.toDGA).map (unregradeHom f), rfl⟩

variable {A s}

/-- Regrading preserves homotopic projectivity. -/
theorem leftOrthogonal_regrade {P : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hP : (acyclic' A.toDGA).leftOrthogonal ((toHomotopyCategory A.toDGA).obj P)) :
    (acyclic' (A.regradeEven s).toDGA).leftOrthogonal
      ((toHomotopyCategory (A.regradeEven s).toDGA).obj (A.regradeEvenMod s P)) := by
  intro Y f hY
  obtain ⟨Z⟩ := Y
  have hZ : (A.regradeEvenInvMod s Z).toCochainComplex.Acyclic := acyclic_regradeEvenInvMod hY
  let e := (toHomotopyCategory (A.regradeEven s).toDGA).mapIso (regradeInvIso Z)
  suffices h : f ≫ e.hom = 0 by
    simpa using congrArg (· ≫ e.inv) h
  obtain ⟨g, hg⟩ := (A.regradeHomotopyFunctor s).map_surjective (f ≫ e.hom)
  rw [hP g hZ, Functor.map_zero] at hg
  exact hg.symm

/-- Maps in the homotopy category correspond under regrading. -/
def regradeHomotopyHomEquiv (M N : DifferentialGradedModule.{0, 0, 0} A.toDGA) :
    ((toHomotopyCategory A.toDGA).obj M ⟶ (toHomotopyCategory A.toDGA).obj N) ≃
      ((toHomotopyCategory (A.regradeEven s).toDGA).obj (A.regradeEvenMod s M) ⟶
        (toHomotopyCategory (A.regradeEven s).toDGA).obj (A.regradeEvenMod s N)) :=
  Equiv.ofBijective ((A.regradeHomotopyFunctor s).map)
    ⟨(A.regradeHomotopyFunctor s).map_injective, (A.regradeHomotopyFunctor s).map_surjective⟩

/-- Derived maps out of a homotopically projective module into every shift correspond under
regrading. -/
def regradeDerivedHomEquiv {P : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hP : (acyclic' A.toDGA).leftOrthogonal ((toHomotopyCategory A.toDGA).obj P))
    (N : DifferentialGradedModule.{0, 0, 0} A.toDGA) (j : ℤ) :
    ((toDerivedCategory' A.toDGA).obj P ⟶ ((toDerivedCategory' A.toDGA).obj N)⟦j⟧) ≃
      ((toDerivedCategory' (A.regradeEven s).toDGA).obj (A.regradeEvenMod s P) ⟶
        ((toDerivedCategory' (A.regradeEven s).toDGA).obj (A.regradeEvenMod s N))⟦j⟧) := by
  let H := toHomotopyCategory A.toDGA
  let H' := toHomotopyCategory (A.regradeEven s).toDGA
  let Q := (quasiIsomorphisms' A.toDGA).Q
  let Q' := (quasiIsomorphisms' (A.regradeEven s).toDGA).Q
  let ΦP := A.regradeEvenMod s P
  let ΦN := A.regradeEvenMod s N
  have hΦP := leftOrthogonal_regrade (s := s) hP
  -- the shifted target, on both sides
  let eN : (H.obj N)⟦j⟧ ≅ H.obj (shift N j) :=
    ((H.commShiftIso j).app N).symm ≪≫ H.mapIso (eqToIso (congrArg (·.obj N)
      (shiftFunctor_eq_shiftFunctor (A := A.toDGA) j)))
  let eN' : (H'.obj ΦN)⟦j⟧ ≅ H'.obj (shift ΦN j) :=
    ((H'.commShiftIso j).app ΦN).symm ≪≫ H'.mapIso (eqToIso (congrArg (·.obj ΦN)
      (shiftFunctor_eq_shiftFunctor (A := (A.regradeEven s).toDGA) j)))
  let e1 : (Q.obj (H.obj P) ⟶ (Q.obj (H.obj N))⟦j⟧) ≃ (H.obj P ⟶ H.obj (shift N j)) :=
    (Iso.homCongr (Iso.refl _) (((Q.commShiftIso j).app (H.obj N)).symm ≪≫ Q.mapIso eN)).trans
      (Equiv.ofBijective Q.map (bijective_q_map_of_leftOrthogonal hP _)).symm
  let e2 : (H'.obj ΦP ⟶ H'.obj (shift ΦN j)) ≃ (Q'.obj (H'.obj ΦP) ⟶ (Q'.obj (H'.obj ΦN))⟦j⟧) :=
    (Equiv.ofBijective Q'.map (bijective_q_map_of_leftOrthogonal hΦP _)).trans
      (Iso.homCongr (Iso.refl _) (((Q'.commShiftIso j).app (H'.obj ΦN)).symm ≪≫ Q'.mapIso eN').symm)
  exact e1.trans ((regradeHomotopyHomEquiv P (shift N j)).trans
    ((Iso.homCongr (Iso.refl _) (H'.mapIso (regradeShiftIso N j))).trans e2))

end Derived

end IntegralARC.Lift.FiniteDirectedDGA
