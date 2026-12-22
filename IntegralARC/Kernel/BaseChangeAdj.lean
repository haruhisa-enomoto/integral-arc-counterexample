module

public import IntegralARC.Kernel.DedekindEnd
public import IntegralARC.Kernel.ShiftKernel

/-! # Scalar extension is left adjoint to restriction, on maps out of finite cells

A map of DG `B`-modules `X → N|_B`, with `N` over `k ⊗ B`, extends `k`-linearly to `k ⊗ X → N`,
and so do homotopies. Hence derived maps out of a finite cell `X` into `N|_B` vanish exactly
when derived maps out of `k ⊗ X` into `N` vanish. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits IntegralARC.Lift IntegralARC.Line
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule

section Lift

variable (k : Type) [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} ℤ}
  (X : DifferentialGradedModule.{0, 0, 0} B)
  (N : DifferentialGradedModule.{0, 0, 0} (baseChangeDGA k B))

/-- The `k`-linear extension of an additive map out of `X`. -/
def liftBCLin (g : X.M →+ N.M) : (baseChangeDGMod k X).M →ₗ[k] N.M :=
  (LinearMap.liftBaseChange k
    (({ toFun := fun x ↦ g x.val
        map_zero' := g.map_zero
        map_add' := fun x y ↦ g.map_add x.val y.val } : AsAb X.M →+ N.M).toIntLinearMap)).comp
    BaseDGModCarrier.toTensorEquiv.toLinearMap

theorem liftBCLin_tmul (g : X.M →+ N.M) (r : k) (x : X.M) :
    liftBCLin k X N g ⟨r ⊗ₜ[ℤ] (⟨x⟩ : AsAb X.M)⟩ = r • g x :=
  LinearMap.liftBaseChange_tmul _ _ _ _

variable {k X N}

theorem liftBCLin_smul {g : X.M →+ N.M}
    (hg : ∀ (x : X.M) (b : B.A), g (MulOpposite.op b • x) = MulOpposite.op (baseIncl k b) • g x)
    (z : (baseChangeDGMod k X).M) (a : (baseChangeDGA k B).A) :
    liftBCLin k X N g (MulOpposite.op a • z) = MulOpposite.op a • liftBCLin k X N g z := by
  induction z using bcMod_induction k X with
  | hadd u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]
  | htmul s x =>
    induction a using bcAlg_induction k with
    | hadd a a' ha ha' => rw [MulOpposite.op_add, add_smul, map_add, add_smul, ha, ha']
    | htmul r b =>
      rw [BaseDGModCarrier.op_tmul_smul_tmul, liftBCLin_tmul, liftBCLin_tmul, hg,
        op_tmul_smul_eq, op_smul_smul_comm, smul_smul]

variable (k X N)

/-- A map into the restriction, as an additive map into `N`. -/
def addOf {Y : DifferentialGradedModule.{0, 0, 0} B} (g : Y.M →ₗ[ℤ] (restrictBC k N).M) :
    Y.M →+ N.M where
  toFun x := g x
  map_zero' := g.map_zero
  map_add' := g.map_add

/-- The `k`-linear extension of a map `X → N|_B`. -/
def liftBC (g : X ⟶ restrictBC k N) : baseChangeDGMod k X ⟶ N where
  toFun := liftBCLin k X N (addOf k N g.toFun)
  map_smul z a := liftBCLin_smul (fun x b ↦ g.map_smul x b) z a
  map_grading n z hz := by
    refine bcMod_grading_induction (P := fun z ↦ liftBCLin k X N (addOf k N g.toFun) z ∈
      N.grading n) k X ?_ ?_ hz
    · intro u v hu hv
      rw [map_add]
      exact add_mem hu hv
    · intro r x hx
      rw [liftBCLin_tmul]
      exact Submodule.smul_mem _ r (g.map_grading n x hx)
  map_d := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply]
    induction z using bcMod_induction k X with
    | hadd u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | htmul r x =>
      change liftBCLin k X N _ (BaseDGModCarrier.diff k X ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩) =
        N.d (liftBCLin k X N _ ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩)
      rw [BaseDGModCarrier.diff_tmul, liftBCLin_tmul, liftBCLin_tmul, map_smul]
      congr 1
      exact congrArg (fun φ ↦ φ x) g.map_d

theorem liftBC_incBC (g : X ⟶ restrictBC k N) (x : X.M) :
    (liftBC k X N g).toFun (incBC k X x) = g.toFun x := by
  change liftBCLin k X N _ ⟨(1 : k) ⊗ₜ[ℤ] ⟨x⟩⟩ = _
  rw [liftBCLin_tmul, one_smul]
  rfl

theorem liftBC_unique (φ : baseChangeDGMod k X ⟶ N) :
    liftBC k X N (unitBC k X ≫ restrictBCMap k φ) = φ := by
  apply DifferentialGradedModule.Hom.ext
  apply LinearMap.ext
  intro z
  induction z using bcMod_induction k X with
  | hadd u v hu hv => rw [map_add, map_add, hu, hv]
  | htmul r x =>
    change liftBCLin k X N _ ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ = _
    rw [liftBCLin_tmul, tmul_eq_smul_incBC, map_smul]
    rfl

variable {k X N}

/-- A homotopy into the restriction extends to a homotopy of the extensions. -/
def liftBCHomotopy {g g' : X ⟶ restrictBC k N} (h : Homotopy g g') :
    Homotopy (liftBC k X N g) (liftBC k X N g') where
  toLinearMap :=
    { toFun := liftBCLin k X N
        { toFun := fun x ↦ h.toLinearMap x
          map_zero' := h.toLinearMap.map_zero
          map_add' := h.toLinearMap.map_add }
      map_add' := map_add _
      map_smul' a z := liftBCLin_smul (fun x b ↦ h.toLinearMap.map_smul (MulOpposite.op b) x) z
        (MulOpposite.unop a) }
  map_grading n z hz := by
    refine bcMod_grading_induction (P := fun z ↦ liftBCLin k X N _ z ∈ N.grading (n - 1)) k X
      ?_ ?_ hz
    · intro u v hu hv
      rw [map_add]
      exact add_mem hu hv
    · intro r x hx
      rw [liftBCLin_tmul]
      exact Submodule.smul_mem _ r (h.map_grading n x hx)
  homotopy_eq z := by
    induction z using bcMod_induction k X with
    | hadd u v hu hv =>
      simp only [map_add] at hu hv ⊢
      rw [add_sub_add_comm, hu, hv]
      abel
    | htmul r x =>
      change liftBCLin k X N _ ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ - liftBCLin k X N _ ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩ =
        N.d (liftBCLin k X N _ ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩) +
          liftBCLin k X N _ (BaseDGModCarrier.diff k X ⟨r ⊗ₜ[ℤ] ⟨x⟩⟩)
      rw [BaseDGModCarrier.diff_tmul, liftBCLin_tmul, liftBCLin_tmul, liftBCLin_tmul,
        liftBCLin_tmul, map_smul, ← smul_sub, ← smul_add]
      congr 1
      exact h.homotopy_eq x

/-- A homotopy of maps out of the scalar extension restricts along the unit. -/
def restrictBCHomotopy {φ φ' : baseChangeDGMod k X ⟶ N} (H : Homotopy φ φ') :
    Homotopy (unitBC k X ≫ restrictBCMap k φ) (unitBC k X ≫ restrictBCMap k φ') where
  toLinearMap :=
    { toFun := fun x ↦ H.toLinearMap (incBC k X x)
      map_add' x y := by rw [map_add, map_add]; rfl
      map_smul' b x := by
        induction b using MulOpposite.rec' with
        | h b =>
          change H.toLinearMap (incBC k X (MulOpposite.op b • x)) =
            MulOpposite.op (baseIncl k b) • H.toLinearMap (incBC k X x)
          rw [incBC_smul, map_smul] }
  map_grading n x hx := H.map_grading n _ (incBC_mem k X hx)
  homotopy_eq x := by
    change φ.toFun (incBC k X x) - φ'.toFun (incBC k X x) =
      N.d (H.toLinearMap (incBC k X x)) + H.toLinearMap (incBC k X (X.d x))
    rw [← incBC_d]
    exact H.homotopy_eq _

end Lift

/-- Restriction commutes with shifts. -/
def restrictBCShiftHom (k : Type) [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (N : DifferentialGradedModule.{0, 0, 0} (baseChangeDGA k B)) (m : ℤ) :
    restrictBC k (DifferentialGradedModule.shift N m) ⟶
      DifferentialGradedModule.shift (restrictBC k N) m where
  toFun := intLin (AddMonoidHom.id N.M)
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := DFunLike.ext _ _ fun _ ↦ rfl

def restrictBCShiftInv (k : Type) [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (N : DifferentialGradedModule.{0, 0, 0} (baseChangeDGA k B)) (m : ℤ) :
    DifferentialGradedModule.shift (restrictBC k N) m ⟶
      restrictBC k (DifferentialGradedModule.shift N m) where
  toFun := intLin (AddMonoidHom.id N.M)
  map_smul _ _ := rfl
  map_grading _ _ hx := hx
  map_d := DFunLike.ext _ _ fun _ ↦ rfl

def restrictBCShiftIso (k : Type) [CommRing k] {B : DifferentialGradedAlgebra.{0, 0} ℤ}
    (N : DifferentialGradedModule.{0, 0, 0} (baseChangeDGA k B)) (m : ℤ) :
    restrictBC k (DifferentialGradedModule.shift N m) ≅
      DifferentialGradedModule.shift (restrictBC k N) m where
  hom := restrictBCShiftHom k N m
  inv := restrictBCShiftInv k N m
  hom_inv_id := DifferentialGradedModule.Hom.ext (DFunLike.ext _ _ fun _ ↦ rfl)
  inv_hom_id := DifferentialGradedModule.Hom.ext (DFunLike.ext _ _ fun _ ↦ rfl)

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

section Derived

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
  {P Y : DifferentialGradedModule.{0, 0, 0} A}

/-- Derived maps out of a homotopically projective module come from DG maps. -/
theorem exists_map_eq (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P))
    (f : (toDerivedCategory' A).obj P ⟶ (toDerivedCategory' A).obj Y) :
    ∃ φ : P ⟶ Y, (toDerivedCategory' A).map φ = f := by
  obtain ⟨g, rfl⟩ := (bijective_q_map_of_leftOrthogonal hP ((toHomotopyCategory A).obj Y)).2 f
  obtain ⟨φ, rfl⟩ := (toHomotopyCategory A).map_surjective g
  exact ⟨φ, rfl⟩

/-- DG maps out of a homotopically projective module with equal derived images are
homotopic. -/
theorem homotopic_of_map_eq (hP : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj P))
    {φ φ' : P ⟶ Y} (h : (toDerivedCategory' A).map φ = (toDerivedCategory' A).map φ') :
    Homotopic φ φ' := by
  have h' := (bijective_q_map_of_leftOrthogonal hP ((toHomotopyCategory A).obj Y)).1 h
  exact (Quotient.functor_map_eq_iff (homotopyRel A) φ φ').mp h'

theorem map_eq_of_homotopic {φ φ' : P ⟶ Y} (h : Homotopic φ φ') :
    (toDerivedCategory' A).map φ = (toDerivedCategory' A).map φ' := by
  change (quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map φ) =
    (quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map φ')
  rw [(Quotient.functor_map_eq_iff (homotopyRel A) φ φ').mpr h]

end Derived

/-- **Derived maps out of a finite cell into a restriction vanish exactly when derived maps out
of its scalar extension vanish.** -/
theorem subsingleton_restrictBC_iff (k : Type) [Field k] (D : FiniteDirectedDGA ℤ)
    {X : DifferentialGradedModule.{0, 0, 0} D.toDGA} (hX : D.HasFiniteVertexCell X)
    (N : DifferentialGradedModule.{0, 0, 0} (baseChangeDGA k D.toDGA)) :
    Subsingleton ((toDerivedCategory' D.toDGA).obj X ⟶
        (toDerivedCategory' D.toDGA).obj (restrictBC k N)) ↔
      Subsingleton (fMark k D X ⟶ (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj N) := by
  have hbc : (acyclic' (baseChangeDGA k D.toDGA)).leftOrthogonal
      ((toHomotopyCategory (baseChangeDGA k D.toDGA)).obj (baseChangeDGMod k X)) :=
    (baseChangeDGMod_hasFiniteVertexCell k D hX).leftOrthogonal_acyclic
  have hXo := hX.leftOrthogonal_acyclic
  constructor
  · intro hs
    refine ⟨fun f f' ↦ ?_⟩
    obtain ⟨φ, rfl⟩ := exists_map_eq hbc f
    obtain ⟨φ', rfl⟩ := exists_map_eq hbc f'
    obtain ⟨H⟩ := homotopic_of_map_eq hXo (hs.elim
      ((toDerivedCategory' D.toDGA).map (unitBC k X ≫ restrictBCMap k φ))
      ((toDerivedCategory' D.toDGA).map (unitBC k X ≫ restrictBCMap k φ')))
    have := liftBCHomotopy H
    rw [liftBC_unique, liftBC_unique] at this
    exact map_eq_of_homotopic ⟨this⟩
  · intro hs
    refine ⟨fun f f' ↦ ?_⟩
    obtain ⟨g, rfl⟩ := exists_map_eq hXo f
    obtain ⟨g', rfl⟩ := exists_map_eq hXo f'
    obtain ⟨H⟩ := homotopic_of_map_eq hbc (hs.elim
      ((toDerivedCategory' (baseChangeDGA k D.toDGA)).map (liftBC k X N g))
      ((toDerivedCategory' (baseChangeDGA k D.toDGA)).map (liftBC k X N g')))
    have := restrictBCHomotopy H
    have e : ∀ g : X ⟶ restrictBC k N, unitBC k X ≫ restrictBCMap k (liftBC k X N g) = g :=
      fun g ↦ DifferentialGradedModule.Hom.ext (DFunLike.ext _ _ fun x ↦ liftBC_incBC k X N g x)
    rw [e, e] at this
    exact map_eq_of_homotopic ⟨this⟩

/-- The shifted form: derived maps from `k ⊗ X` to shifts of `k ⊗ Y` vanish exactly when derived
maps from `X` to the same shifts of `(k ⊗ Y)|_B` vanish. -/
theorem subsingleton_fMark_shift_iff (k : Type) [Field k] (D : FiniteDirectedDGA ℤ)
    {X : DifferentialGradedModule.{0, 0, 0} D.toDGA} (hX : D.HasFiniteVertexCell X)
    (Y : DifferentialGradedModule.{0, 0, 0} D.toDGA) (m : ℤ) :
    Subsingleton ((toDerivedCategory' D.toDGA).obj X ⟶
        ((toDerivedCategory' D.toDGA).obj (restrictBC k (baseChangeDGMod k Y)))⟦m⟧) ↔
      Subsingleton (fMark k D X ⟶ (fMark k D Y)⟦m⟧) := by
  have e1 : ((toDerivedCategory' D.toDGA).obj (restrictBC k (baseChangeDGMod k Y)))⟦m⟧ ≅
      (toDerivedCategory' D.toDGA).obj
        (restrictBC k (DifferentialGradedModule.shift (baseChangeDGMod k Y) m)) :=
    (qShiftIso _ m).symm ≪≫ (toDerivedCategory' D.toDGA).mapIso (restrictBCShiftIso k _ m).symm
  have e2 : (fMark k D Y)⟦m⟧ ≅ (toDerivedCategory' (baseChangeDGA k D.toDGA)).obj
      (DifferentialGradedModule.shift (baseChangeDGMod k Y) m) := (qShiftIso _ m).symm
  rw [(Iso.homCongr (Iso.refl _) e1).subsingleton_congr,
    (Iso.homCongr (Iso.refl _) e2).subsingleton_congr]
  exact subsingleton_restrictBC_iff k D hX _

end IntegralARC.Kernel
