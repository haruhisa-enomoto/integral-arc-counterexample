module

public import IntegralARC.Kernel.CompactSplit

/-! # Rows in a module with prescribed coordinates

A list of idempotents can label the rows or columns of a rectangular
matrix. The test here only uses the common support, action, degree and
differential on a single row.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite WindowLift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0,0} k}
  {W : Type} [AddCommGroup W] [Module k W] {L : Type}

structure RowSpec (A : DifferentialGradedAlgebra.{0,0} k) (W L : Type)
    [AddCommGroup W] [Module k W] where
  supp : L → W → Prop
  degree : ℤ → W → Prop
  d : W → W
  act : A.A → W → W
  supp_zero : ∀ e, supp e 0
  d_zero : d 0 = 0
  act_zero : ∀ a, act a 0 = 0

local instance (X : DifferentialGradedModule.{0,0,0} A) : Module A.Aᵐᵒᵖ X.M := X.rmodule

structure Chart (S : RowSpec A W L) (X : DifferentialGradedModule.{0,0,0} A)
    {J : Type} (l : J → L) where
  m : X.M →ₗ[k] (J → W)
  inj : Function.Injective m
  supp : ∀ x j, S.supp (l j) (m x j)
  onto : ∀ f, (∀ j, S.supp (l j) (f j)) → ∃ x, m x = f
  deg : ∀ n x, x ∈ X.grading n ↔ ∀ j, S.degree n (m x j)
  diff : ∀ x j, m (X.d x) j = S.d (m x j)
  mul : ∀ x a j, m (op a • x) j = S.act a (m x j)

namespace Chart

variable {S : RowSpec A W L} {X Y : DifferentialGradedModule.{0,0,0} A}
  {J J' : Type} {l : J → L} {l' : J' → L} (C : Chart S X l) (D : Chart S Y l')

def reindex (e : J' ≃ J) (he : ∀ j, l (e j) = l' j) : Chart S X l' where
  m :=
    { toFun := fun x j ↦ C.m x (e j)
      map_add' := fun _ _ ↦ by rw [map_add]; rfl
      map_smul' := fun _ _ ↦ by rw [map_smul]; rfl }
  inj x y h := C.inj (funext fun j ↦ by
    simpa using (show C.m x (e (e.symm j)) = C.m y (e (e.symm j)) from congrFun h (e.symm j)))
  supp x j := (he j) ▸ C.supp x (e j)
  onto f h := by
    have hs (j : J) : S.supp (l j) (f (e.symm j)) := by
      simpa only [← he, Equiv.apply_symm_apply] using (h (e.symm j))
    obtain ⟨x, hx⟩ := C.onto _ hs
    exact ⟨x, funext fun j ↦ by change C.m x (e j) = _; simp [hx]⟩
  deg n x := (C.deg n x).trans e.surjective.forall
  diff x j := C.diff x (e j)
  mul x a j := C.mul x a (e j)

include C in
theorem degree_zero (n : ℤ) (j : J) : S.degree n (0 : W) := by
  simpa using (C.deg n 0).mp (zero_mem _) j

/-- Pull an array map back along two sets of coordinates. -/
def hom (f : X.M →ₗ[k] (J' → W))
    (hs : ∀ x j, S.supp (l' j) (f x j))
    (hg : ∀ n x, x ∈ X.grading n → ∀ j, S.degree n (f x j))
    (hd : ∀ x j, f (X.d x) j = S.d (f x j))
    (ha : ∀ x a j, f (op a • x) j = S.act a (f x j)) : X ⟶ Y :=
  let g := fun x ↦ (D.onto (f x) (hs x)).choose
  have h (x) : D.m (g x) = f x := (D.onto (f x) (hs x)).choose_spec
  { toFun :=
      { toFun := g
        map_add' := fun x y ↦ D.inj (by rw [h, map_add, map_add, h, h])
        map_smul' := fun c x ↦ D.inj (by rw [h, map_smul, RingHom.id_apply, map_smul, h]) }
    map_smul x a := D.inj (by
      change D.m (g (op a • x)) = D.m (op a • g x)
      funext j
      rw [h, D.mul, h, ha])
    map_grading n x hx := (D.deg n (g x)).mpr (by rw [h]; exact hg n x hx)
    map_d := LinearMap.ext fun x ↦ D.inj (by
      change D.m (g (X.d x)) = D.m (Y.d (g x))
      funext j
      rw [h, D.diff, h, hd]) }

theorem m_hom (f : X.M →ₗ[k] (J' → W)) (hs hg hd ha) (x : X.M) :
    D.m ((D.hom f hs hg hd ha).toFun x) = f x :=
  (D.onto (f x) (hs x)).choose_spec

variable {Z : DifferentialGradedModule.{0,0,0} A}

theorem ext_hom {f g : X ⟶ Y} (h : ∀ x, D.m (f.toFun x) = D.m (g.toFun x)) : f = g := by
  apply DifferentialGradedModule.Hom.ext
  exact LinearMap.ext (fun x ↦ D.inj (h x))

def idHom (D : Chart S Y l) : X ⟶ Y :=
  D.hom C.m C.supp (fun n x ↦ (C.deg n x).mp) C.diff C.mul

theorem m_idHom (D : Chart S Y l) (x : X.M) : D.m ((C.idHom D).toFun x) = C.m x :=
  D.m_hom _ _ _ _ _ _

def iso (D : Chart S Y l) : X ≅ Y where
  hom := C.idHom D
  inv := D.idHom C
  hom_inv_id := C.ext_hom fun x ↦ (D.m_idHom C _).trans (C.m_idHom D x)
  inv_hom_id := D.ext_hom fun x ↦ (C.m_idHom D _).trans (D.m_idHom C x)

include C in
theorem lifts {ι : Type} (T : ι → derivedCategory' A) [∀ i, IsCompactObject.{0} (T i)]
    (D : Chart S Y l) (h : Lifts T X) : Lifts T Y :=
  localCompactImage_of_iso ((toDerivedCategory' A).mapIso (C.iso D)) h

end Chart

end IntegralARC.Kernel
