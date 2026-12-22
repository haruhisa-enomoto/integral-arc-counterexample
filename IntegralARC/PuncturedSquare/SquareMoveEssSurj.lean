/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Lift.PathLift
public import IntegralARC.PuncturedSquare.SquareMoveFF
public import IntegralARC.Kernel.ProjectiveRestriction
public import IntegralARC.Kernel.WeightedProjective

/-! # Essential surjectivity of the first-coordinate shuffle successor functor (Lemma 4.3)

Constructs the opposite graded endomorphism DGA `oppEndDGA X`, the single-pin module extension
`extendByPin`, the comparison criterion `extendByPin_iso_of_strict_qi` via the variation triangle,
and lifts `regularModule S_V` across `rHomD (shuffleSuccBim1 ...)` to obtain the derived
equivalence `shuffleSuccBim1_equiv`.
-/

@[expose] public noncomputable section

namespace IntegralARC.PuncturedSquare

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Kernel IntegralARC.ProjectiveLine
open scoped TensorProduct GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

local instance (priority := high) smESAlgModHigh {R : Type 0} [CommRing R]
    (A : DifferentialGradedAlgebra.{0, 0} R) : Module R A.A := A.isAlg.toModule

local instance (priority := high) smESModHigh {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} A) :
    Module R M.M := M.module

lemma ofPath_cons_eq {R : Type} [CommRing R] {V : Type} [Quiver V]
    {i j k : V} (r : Quiver.Path i j) (e : j ⟶ k) :
    (ofPath ⟨i, k, r.cons e⟩ : pathAlgebra R V) = ofArrow e * ofPath ⟨i, j, r⟩ := by
  rw [ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]; rfl

lemma sgn_add_es (a b : ℤ) : ((a + b).negOnePow : ℤ) = (a.negOnePow : ℤ) * (b.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Units.val_mul]

lemma zsmul_comm_rmod {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) (n : ℤ) (x : X.M) :
    X.rmodule.smul (op a) (n • x) = n • X.rmodule.smul (op a) x := by
  rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R]
  exact rmod_smul_comm_R X a (n : R) x

lemma sgn_sq_es (a : ℤ) : (a.negOnePow : ℤ) * (a.negOnePow : ℤ) = 1 := by
  rw [← sgn_add_es, ← two_mul, Int.negOnePow_even _ ⟨a, by ring⟩, Units.val_one]

lemma tensorInclLeft_mul_right {R : Type} [CommRing R] (D B : DifferentialGradedAlgebra.{0, 0} R)
    (a : D.A) (b : B.A) :
    (tensorInclLeft D B).toAlgebraHom a * (tensorInclRight D B).toAlgebraHom b =
      GradedTensorProduct.of R D.grading B.grading (a ⊗ₜ[R] b) := by
  change GradedTensorProduct.includeLeft D.grading B.grading a *
    GradedTensorProduct.includeRight D.grading B.grading b = _
  rw [GradedTensorProduct.includeLeft_apply, GradedTensorProduct.includeRight_apply]
  exact (GradedTensorProduct.tmul_zero_coe_mul_coe_tmul D.grading B.grading a
    ⟨1, SetLike.one_mem_graded _⟩ ⟨1, SetLike.one_mem_graded _⟩ b).trans
    (by rw [mul_one, one_mul])

/-! ## Section 1: Opposite graded endomorphism DGA -/

section OppEnd

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}

/-- Homogeneous `R`-linear endomorphisms of degree `m` inside `(Module.End R X.M)ᵐᵒᵖ`. -/
def homogEndSub (X : DifferentialGradedModule.{0, 0, 0} A) (m : ℤ) :
    Submodule R (Module.End R X.M)ᵐᵒᵖ where
  carrier := { f | ∀ (p : ℤ) (x : X.M), x ∈ X.grading p → f.unop x ∈ X.grading (p + m) }
  add_mem' hf hg p x hx := Submodule.add_mem _ (hf p x hx) (hg p x hx)
  zero_mem' p _ _ := Submodule.zero_mem _
  smul_mem' r f hf p x hx := Submodule.smul_mem _ r (hf p x hx)

/-- The `R`-subalgebra of finite sums of homogeneous endomorphisms in `(Module.End R X.M)ᵐᵒᵖ`. -/
def oppEndSubalg (X : DifferentialGradedModule.{0, 0, 0} A) :
    Subalgebra R (Module.End R X.M)ᵐᵒᵖ where
  carrier := (⨆ m : ℤ, homogEndSub X m : Submodule R (Module.End R X.M)ᵐᵒᵖ)
  add_mem' hf hg := Submodule.add_mem _ hf hg
  algebraMap_mem' r := Submodule.mem_iSup_of_mem 0 fun p x hx ↦ by
    change r • x ∈ X.grading (p + 0); rw [add_zero]; exact Submodule.smul_mem _ r hx
  one_mem' := Submodule.mem_iSup_of_mem 0 fun p x hx ↦ by
    change x ∈ X.grading (p + 0); rwa [add_zero]
  mul_mem' {f g} hf hg := by
    change f ∈ ⨆ m : ℤ, homogEndSub X m at hf
    change g ∈ ⨆ m : ℤ, homogEndSub X m at hg
    change f * g ∈ ⨆ m : ℤ, homogEndSub X m
    induction hf using Submodule.iSup_induction' with
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => rw [add_mul]; exact Submodule.add_mem _ hu hv
    | mem m₁ u hu =>
      induction hg using Submodule.iSup_induction' with
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hv₁ hv₂ => rw [mul_add]; exact Submodule.add_mem _ hv₁ hv₂
      | mem m₂ v hv =>
        refine Submodule.mem_iSup_of_mem (m₁ + m₂) fun p x hx ↦ ?_
        change v.unop (u.unop x) ∈ X.grading (p + (m₁ + m₂))
        rw [← add_assoc]; exact hv (p + m₁) (u.unop x) (hu p x hx)

/-- Degree-`m` piece of `oppEndSubalg X`. -/
def oppEndGr (X : DifferentialGradedModule.{0, 0, 0} A) (m : ℤ) :
    Submodule R (oppEndSubalg X) :=
  (homogEndSub X m).comap (oppEndSubalg X).val.toLinearMap

lemma oppEndGr_internal (X : DifferentialGradedModule.{0, 0, 0} A) :
    DirectSum.IsInternal (oppEndGr X) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro m
    rw [Submodule.disjoint_def]
    intro f hfm hfne
    apply Subtype.ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro x
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero => simp [map_zero]
    | add a b ha hb =>
      exact (map_add (f.1.unop - 0) a b |> fun _ ↦ (map_add f.1.unop a b).trans (by
        change f.1.unop a + f.1.unop b = (0 : Module.End R X.M) (a + b)
        exact (congrArg₂ (· + ·) ha hb).trans (by simp)))
    | @homogeneous p x =>
      have h1 : f.1.unop x.1 ∈ X.grading (p + m) := hfm p x.1 x.2
      have h2 : f.1.unop x.1 ∈ ⨆ (k : ℤ) (_ : k ≠ m), X.grading (p + k) := by
        clear hfm h1
        induction hfne using Submodule.iSup_induction' with
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
        | mem k g hg =>
          induction hg using Submodule.iSup_induction' with
          | zero => exact Submodule.zero_mem _
          | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
          | mem hkm g' hg' =>
            exact Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hkm (hg' p x.1 x.2))
      have hind := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top X.grading).mp
        (DirectSum.Decomposition.isInternal X.grading)).1
      have hdisj := hind (p + m)
      have hle : (⨆ (k : ℤ) (_ : k ≠ m), X.grading (p + k)) ≤ ⨆ (q : ℤ) (_ : q ≠ p + m), X.grading q :=
        iSup₂_le fun k hkm ↦ le_iSup₂_of_le (p + k) (fun h ↦ hkm (add_left_cancel h)) le_rfl
      exact (Submodule.disjoint_def.mp hdisj) _ h1 (hle h2)
  · rw [eq_top_iff]
    rintro ⟨f, hf⟩ htop
    clear htop
    have hf' : ∀ u (hu : u ∈ ⨆ m : ℤ, homogEndSub X m), (⟨u, hu⟩ : oppEndSubalg X) ∈ ⨆ m : ℤ, oppEndGr X m := by
      intro u hu
      induction hu using Submodule.iSup_induction' with
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
      | mem m v hv => exact Submodule.mem_iSup_of_mem m hv
    exact hf' f hf

/-- Raw super-commutator differential `f ↦ (d ∘ f - f ∘ d) ∘ koszulParity X`. -/
def oppEndDRaw (X : DifferentialGradedModule.{0, 0, 0} A) (f : Module.End R X.M) : Module.End R X.M :=
  (X.d.comp f - f.comp X.d).comp (koszulParity X)

lemma oppEndDRaw_of_mem (X : DifferentialGradedModule.{0, 0, 0} A) (f : Module.End R X.M)
    {p : ℤ} {x : X.M} (hx : x ∈ X.grading p) :
    oppEndDRaw X f x = (p.negOnePow : ℤ) • (X.d (f x) - f (X.d x)) := by
  change (X.d.comp f - f.comp X.d) (koszulParity X x) = _
  rw [koszulParity_of_mem X hx, map_zsmul]; rfl

/-- The opposite graded endomorphism DGA of `X` (multiplication `f * g = g ∘ f`, left-Leibniz `d`). -/
def oppEndDGA (X : DifferentialGradedModule.{0, 0, 0} A) : DifferentialGradedAlgebra.{0, 0} R where
  A := oppEndSubalg X
  ring := inferInstance
  isAlg := inferInstance
  grading := oppEndGr X
  gradedAlg :=
    letI : SetLike.GradedMonoid (oppEndGr X) :=
      { one_mem := fun p x hx ↦ by change x ∈ X.grading (p + 0); rwa [add_zero]
        mul_mem := fun m₁ m₂ f g hf hg p x hx ↦ by
          change g.1.unop (f.1.unop x) ∈ X.grading (p + (m₁ + m₂))
          rw [← add_assoc]; exact hg (p + m₁) (f.1.unop x) (hf p x hx) }
    { toGradedMonoid := inferInstance
      toDecomposition := (oppEndGr_internal X).chooseDecomposition }
  d :=
    { toFun := fun f ↦ ⟨op (oppEndDRaw X f.1.unop), by
        rcases f with ⟨fv, hf2⟩
        change fv ∈ ⨆ m : ℤ, homogEndSub X m at hf2
        change op (oppEndDRaw X fv.unop) ∈ ⨆ m : ℤ, homogEndSub X m
        induction hf2 using Submodule.iSup_induction' with
        | zero =>
          have h0 : op (oppEndDRaw X (0 : (Module.End R X.M)ᵐᵒᵖ).unop) = 0 :=
            MulOpposite.unop_injective (LinearMap.ext fun x ↦ by simp [oppEndDRaw])
          rw [h0]; exact Submodule.zero_mem _
        | add u v _ _ hu hv =>
          have hadd : op (oppEndDRaw X (u + v).unop) = op (oppEndDRaw X u.unop) + op (oppEndDRaw X v.unop) := by
            apply MulOpposite.unop_injective; ext x; simp [oppEndDRaw]; abel
          rw [hadd]; exact Submodule.add_mem _ hu hv
        | mem m u hu =>
          refine Submodule.mem_iSup_of_mem (m + 1) fun p x hx ↦ ?_
          change oppEndDRaw X u.unop x ∈ X.grading (p + (m + 1))
          rw [oppEndDRaw_of_mem X u.unop hx]
          refine zsmul_mem (Submodule.sub_mem _ ?_ ?_) _
          · rw [← add_assoc]; exact X.d_mem (p + m) (u.unop x) (hu p x hx)
          · exact X.mem_grading_congr (by ring) (hu (p + 1) (X.d x) (X.d_mem p x hx))⟩
      map_add' := fun f g ↦ Subtype.ext (MulOpposite.unop_injective (by
        ext x; simp [oppEndDRaw]; abel))
      map_smul' := fun r f ↦ Subtype.ext (MulOpposite.unop_injective (by
        ext x; simp [oppEndDRaw, map_smul, smul_sub])) }
  d_mem := fun m f hf p x hx ↦ by
    change oppEndDRaw X f.1.unop x ∈ X.grading (p + (m + 1))
    rw [oppEndDRaw_of_mem X f.1.unop hx]
    refine zsmul_mem (Submodule.sub_mem _ ?_ ?_) _
    · rw [← add_assoc]; exact X.d_mem (p + m) (f.1.unop x) (hf p x hx)
    · exact X.mem_grading_congr (by ring) (hf (p + 1) (X.d x) (X.d_mem p x hx))
  d_comp_d := LinearMap.ext fun f ↦ Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
    change oppEndDRaw X (oppEndDRaw X f.1.unop) x = 0
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero => exact map_zero _
    | add a b ha hb => rw [map_add, ha, hb, add_zero]
    | @homogeneous p x =>
      rw [oppEndDRaw_of_mem X _ x.2, oppEndDRaw_of_mem X _ x.2, oppEndDRaw_of_mem X _ (X.d_mem p x.1 x.2),
        map_zsmul, map_sub,
        show X.d (X.d (f.1.unop x.1)) = 0 from LinearMap.congr_fun X.d_comp_d _,
        show X.d (X.d x.1) = 0 from LinearMap.congr_fun X.d_comp_d _,
        map_zero, sub_zero, zero_sub, smul_neg, sgn_add_es, Int.negOnePow_one, Units.val_neg,
        Units.val_one, mul_neg_one, neg_smul, sub_neg_eq_add, neg_add_cancel, smul_zero]))
  leibniz := fun a b f g hf hg ↦ Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
    change oppEndDRaw X (g.1.unop.comp f.1.unop) x =
      g.1.unop (oppEndDRaw X f.1.unop x) + (a.negOnePow : ℤ) • oppEndDRaw X g.1.unop (f.1.unop x)
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero => simp [map_zero]
    | add u v hu hv => simp only [map_add, smul_add, hu, hv]; abel
    | @homogeneous p x =>
      have hfx : f.1.unop x.1 ∈ X.grading (p + a) := hf p x.1 x.2
      rw [oppEndDRaw_of_mem X _ x.2, oppEndDRaw_of_mem X _ x.2, oppEndDRaw_of_mem X _ hfx,
        map_zsmul, map_sub, smul_smul, sgn_add_es,
        show (a.negOnePow : ℤ) * ((p.negOnePow : ℤ) * (a.negOnePow : ℤ)) = (p.negOnePow : ℤ) by
          rw [mul_left_comm, sgn_sq_es, mul_one],
        ← smul_add]
      congr 1; simp only [LinearMap.comp_apply]; abel))

/-- Construct a `oppEndDGA X` element from a homogeneous `R`-linear endomorphism of degree `m`. -/
def oppEndMk (X : DifferentialGradedModule.{0, 0, 0} A) (m : ℤ) (f : Module.End R X.M)
    (hf : ∀ (p : ℤ) (x : X.M), x ∈ X.grading p → f x ∈ X.grading (p + m)) :
    (oppEndDGA X).A :=
  ⟨op f, Submodule.mem_iSup_of_mem m hf⟩

/-- Right action of `A` on `X` as a DGA homomorphism `A → oppEndDGA X`. -/
def rightActHom (X : DifferentialGradedModule.{0, 0, 0} A) : A.Hom (oppEndDGA X) where
  toAlgebraHom :=
    let act (a : A.A) : Module.End R X.M :=
      { toFun := fun x ↦ X.rmodule.smul (op a) x
        map_add' := fun x y ↦ X.rmodule.smul_add (op a) x y
        map_smul' := fun r x ↦ rmod_smul_comm_R X a r x }
    { toFun := fun a ↦ ⟨op (act a), by
        induction a using DirectSum.Decomposition.inductionOn A.grading with
        | zero =>
          have h0 : act 0 = 0 := LinearMap.ext fun x ↦ by
            change X.rmodule.smul (op 0) x = 0; rw [MulOpposite.op_zero]; exact X.rmodule.zero_smul x
          rw [h0]; exact Submodule.zero_mem _
        | add a₁ a₂ h₁ h₂ =>
          have ha : op (act (a₁ + a₂)) = op (act a₁) + op (act a₂) :=
            MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
              letI := X.rmodule; change op (a₁ + a₂) • x = op a₁ • x + op a₂ • x
              rw [MulOpposite.op_add, add_smul])
          rw [ha]; exact Submodule.add_mem _ h₁ h₂
        | @homogeneous m a =>
          exact Submodule.mem_iSup_of_mem m fun p x hx ↦ X.smul_mem p m x a.1 hx a.2⟩
      map_one' := Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ X.rmodule.one_smul x))
      map_mul' := fun a b ↦ Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
        letI := X.rmodule; change op (a * b) • x = op b • (op a • x); rw [op_mul, mul_smul]))
      map_zero' := Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
        letI := X.rmodule; change op (0 : A.A) • x = 0; rw [MulOpposite.op_zero, zero_smul]))
      map_add' := fun a b ↦ Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
        letI := X.rmodule; change op (a + b) • x = op a • x + op b • x; rw [MulOpposite.op_add, add_smul]))
      commutes' := fun r ↦ Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
        letI := X.rmodule
        change op (algebraMap R A.A r) • x = r • x
        rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, smul_assoc, op_one, one_smul])) }
  map_grading := fun m a ha p x hx ↦ X.smul_mem p m x a hx ha
  map_d := fun a ↦ Subtype.ext (MulOpposite.unop_injective (LinearMap.ext fun x ↦ by
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero => exact (X.rmodule.smul_zero _).trans (map_zero _).symm
    | add u v hu hv =>
      exact (X.rmodule.smul_add _ u v).trans ((congrArg₂ (· + ·) hu hv).trans (map_add _ u v).symm)
    | @homogeneous p x =>
      change X.rmodule.smul (op (A.d a)) x.1 = oppEndDRaw X _ x.1
      rw [oppEndDRaw_of_mem X _ x.2]
      letI := X.rmodule
      change op (A.d a) • x.1 = (p.negOnePow : ℤ) • (X.d (op a • x.1) - op a • X.d x.1)
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp [map_zero, MulOpposite.op_zero]
      | add a₁ a₂ h₁ h₂ =>
        rw [map_add, MulOpposite.op_add, add_smul, h₁, h₂, MulOpposite.op_add, add_smul, add_smul,
          map_add, ← smul_add]; congr 1; abel
      | @homogeneous m a =>
        rw [X.leibniz p m x.1 a.1 x.2 a.2, add_sub_cancel_left, smul_smul, sgn_sq_es, one_zsmul]))

/-- Equip `X` with a right DG `S`-module structure from a DGA hom `ρ : S → oppEndDGA X`. -/
def modOfOppEndHom {S : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A) (ρ : S.Hom (oppEndDGA X)) :
    DifferentialGradedModule.{0, 0, 0} S :=
  letI : Module S.Aᵐᵒᵖ X.M :=
    { smul := fun s x ↦ (ρ.toAlgebraHom s.unop).1.unop x
      one_smul := fun x ↦ by change (ρ.toAlgebraHom 1).1.unop x = x; rw [map_one]; rfl
      mul_smul := fun s t x ↦ by
        change (ρ.toAlgebraHom (t.unop * s.unop)).1.unop x =
          (ρ.toAlgebraHom s.unop).1.unop ((ρ.toAlgebraHom t.unop).1.unop x)
        rw [map_mul]; rfl
      smul_zero := fun s ↦ map_zero (ρ.toAlgebraHom s.unop).1.unop
      smul_add := fun s x y ↦ map_add (ρ.toAlgebraHom s.unop).1.unop x y
      add_smul := fun s t x ↦ by
        change (ρ.toAlgebraHom (s.unop + t.unop)).1.unop x = _
        rw [map_add]; rfl
      zero_smul := fun x ↦ by
        change (ρ.toAlgebraHom 0).1.unop x = 0
        rw [map_zero]; rfl }
  { M := X.M
    addCommGroup := X.addCommGroup
    module := X.module
    rmodule := inferInstance
    isScalarTower :=
      { smul_assoc := fun r s x ↦ by
          change (ρ.toAlgebraHom (r • s.unop)).1.unop x = r • (ρ.toAlgebraHom s.unop).1.unop x
          rw [map_smul]; rfl }
    grading := X.grading
    decomposition := X.decomposition
    smul_mem := fun p q x s hx hs ↦ ρ.map_grading q s hs p x hx
    d := X.d
    d_mem := X.d_mem
    d_comp_d := X.d_comp_d
    leibniz := fun p q x s hx _ ↦ by
      have hd := congrArg (fun f : (oppEndDGA X).A ↦ f.1.unop x) (ρ.map_d s)
      change (ρ.toAlgebraHom (S.d s)).1.unop x = oppEndDRaw X (ρ.toAlgebraHom s).1.unop x at hd
      rw [oppEndDRaw_of_mem X _ hx] at hd
      have hmul : (p.negOnePow : ℤ) • (ρ.toAlgebraHom (S.d s)).1.unop x =
          X.d ((ρ.toAlgebraHom s).1.unop x) - (ρ.toAlgebraHom s).1.unop (X.d x) := by
        rw [hd, smul_smul, sgn_sq_es, one_zsmul]
      change X.d ((ρ.toAlgebraHom s).1.unop x) =
        (ρ.toAlgebraHom s).1.unop (X.d x) + (p.negOnePow : ℤ) • (ρ.toAlgebraHom (S.d s)).1.unop x
      rw [hmul, add_sub_cancel] }

end OppEnd

/-! ## Section 2: Single-pin extension `extendByPin` and criterion -/

section ExtendByPin

variable {R : Type} [CommRing R]

lemma rightIdem_mem {D B : DifferentialGradedAlgebra.{0, 0} R} {e : B.A} (he : e ∈ B.grading 0) :
    (tensorInclRight D B).toAlgebraHom e ∈ (D.tensorProduct B).grading 0 :=
  (tensorInclRight D B).map_grading 0 e he

/-- The right-corner `B₁`-module `X · (1 ⊗ e_v)` for `X : DGM (D₁ ⊗ B₂)`. -/
def tensorCornerMod {D₁ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (fg : B₁.Hom D₁) (e : B₂.A) (he : e ∈ B₂.grading 0) (hid : e * e = e) (hd : B₂.d e = 0)
    (X : DifferentialGradedModule.{0, 0, 0} (D₁.tensorProduct B₂)) :
    DifferentialGradedModule.{0, 0, 0} B₁ :=
  idemRightMod X ((tensorInclLeft D₁ B₂).comp fg) ((tensorInclRight D₁ B₂).toAlgebraHom e)
    (rightIdem_mem he) (by rw [← map_mul, hid])
    (by exact ((tensorInclRight D₁ B₂).map_d e).symm.trans (by rw [hd, map_zero]))
    (fun b ↦ by
      change (tensorInclLeft D₁ B₂).toAlgebraHom (fg.toAlgebraHom b) * (tensorInclRight D₁ B₂).toAlgebraHom e =
        (tensorInclRight D₁ B₂).toAlgebraHom e * (tensorInclLeft D₁ B₂).toAlgebraHom (fg.toAlgebraHom b)
      generalize fg.toAlgebraHom b = u
      induction u using DirectSum.Decomposition.inductionOn D₁.grading with
      | zero => simp [map_zero]
      | add a₁ a₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
      | @homogeneous m a =>
        have hc := tensorInclRight_mul_left_comm' R a.2 he
        rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
        exact hc.symm)

/-- The boundary map `x ↦ x · (1 ⊗ P₂.b)` from `X · (1 ⊗ e₄)` to `X · (1 ⊗ e₅)`. -/
def pinBdryMap {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (X : DifferentialGradedModule.{0, 0, 0} (D₁.algebra.tensorProduct B₂)) :
    tensorCornerMod P₁.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) X ⟶
      tensorCornerMod P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) X where
  toFun :=
    let bR := (tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b
    { toFun := fun x ↦ ⟨X.rmodule.smul (op bR) x.1, by
        have hbr : P₂.b * P₂.idem P₂.v₅ = P₂.b := P₂.forget_injective (by
          rw [map_mul, P₂.forget_b, P₂.forget_idem]; exact D₂.boundary_right P₂.η)
        letI := X.rmodule
        change op ((tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₅)) • (op bR • x.1) = op bR • x.1
        rw [← mul_smul, ← op_mul, ← map_mul, hbr]⟩
      map_add' := fun x y ↦ Subtype.ext (X.rmodule.smul_add _ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (rmod_smul_comm_R X _ r x.1) }
  map_smul := fun x a ↦ Subtype.ext (by
    letI := X.rmodule
    have hc : (tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b *
        (tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom a) =
        (tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom a) *
        (tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b := by
      generalize P₁.forget.toAlgebraHom a = u
      induction u using DirectSum.Decomposition.inductionOn D₁.algebra.grading with
      | zero => simp [map_zero]
      | add a₁ a₂ h₁ h₂ => simp only [map_add, mul_add, add_mul, h₁, h₂]
      | @homogeneous m u =>
        have h := tensorInclRight_mul_left_comm' R u.2 P₂.b_mem
        rwa [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h
    change op ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b) •
        (op ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom a)) • x.1) =
      op ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom a)) •
        (op ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b) • x.1)
    rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul, hc])
  map_grading := fun p x hx ↦ by
    have hm := X.smul_mem p 0 x.1 _ hx (rightIdem_mem P₂.b_mem)
    rwa [add_zero] at hm
  map_d := LinearMap.ext fun x ↦ Subtype.ext (by
    have hdb : B₂.d P₂.b = 0 := P₂.forget_injective (by
      rw [P₂.forget.map_d, P₂.forget_b, map_zero]
      have hd_eta : D₂.algebra.d (ofArrow P₂.η) = D₂.boundary P₂.η :=
        liftDerivation_ofArrow R D₂.degree D₂.boundary D₂.boundary_right P₂.η
      rw [← hd_eta]; exact LinearMap.congr_fun D₂.algebra.d_comp_d (ofArrow P₂.η))
    have hdbR : (D₁.algebra.tensorProduct B₂).d ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b) = 0 :=
      ((tensorInclRight D₁.algebra B₂).map_d P₂.b).symm.trans (by rw [hdb, map_zero])
    letI := X.rmodule
    change op ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b) • X.d x.1 =
      X.d (op ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b) • x.1)
    generalize x.1 = u
    induction u using DirectSum.Decomposition.inductionOn X.grading with
    | zero => simp [map_zero]
    | add a b ha hb => simp only [map_add, smul_add, ha, hb]
    | @homogeneous p u =>
      rw [X.leibniz p 0 u.1 _ u.2 (rightIdem_mem P₂.b_mem), hdbR, MulOpposite.op_zero,
        zero_smul, smul_zero, add_zero])

lemma tensorInclRight_mul_left_homog (D B : DifferentialGradedAlgebra.{0, 0} R)
    {m k : ℤ} {a : D.A} {b : B.A} (ha : a ∈ D.grading m) (hb : b ∈ B.grading k) :
    (tensorInclRight D B).toAlgebraHom b * (tensorInclLeft D B).toAlgebraHom a =
      ((m * k).negOnePow : ℤ) • ((tensorInclLeft D B).toAlgebraHom a * (tensorInclRight D B).toAlgebraHom b) :=
  tensorInclRight_mul_left_comm' R ha hb

set_option maxHeartbeats 800000 in
/-- Extend a right DG `(D₁ ⊗ B₂)`-module `X` to a right DG `shuffleDGA2 D₁ D₂`-module using a
null-homotopy `H : Homotopy (pinBdryMap P₁ P₂ X) 0`. -/
def extendByPinHom {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (X : DifferentialGradedModule.{0, 0, 0} (D₁.algebra.tensorProduct B₂))
    (H : Homotopy (pinBdryMap P₁ P₂ X) 0) :
    (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).Hom (oppEndDGA X) := by
  let A := D₁.algebra.tensorProduct B₂
  let E := oppEndDGA X
  let e₄A : A.A := (tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₄)
  let e₅A : A.A := (tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₅)
  let X₄ := tensorCornerMod P₁.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) X
  let X₅ := tensorCornerMod P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) X
  let cut4 : X.M →ₗ[R] X₄.M :=
    { toFun := fun x ↦ ⟨X.rmodule.smul (op e₄A) x, by
        letI := X.rmodule; change op e₄A • (op e₄A • x) = op e₄A • x
        rw [← mul_smul, ← op_mul, ← map_mul, P₂.idem_idem]⟩
      map_add' := fun x y ↦ Subtype.ext (X.rmodule.smul_add _ x y)
      map_smul' := fun r x ↦ Subtype.ext (rmod_smul_comm_R X _ r x) }
  let hLin : Module.End R X.M :=
    { toFun := fun x ↦ (H.toLinearMap (cut4 (koszulParity X x))).1
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add]; rfl
      map_smul' := fun r x ↦ by
        rw [map_smul, map_smul]
        letI := X₄.rmodule; letI := X₅.rmodule
        have hr : H.toLinearMap (op (algebraMap R B₁.A r) • cut4 (koszulParity X x)) =
            op (algebraMap R B₁.A r) • H.toLinearMap (cut4 (koszulParity X x)) :=
          H.toLinearMap.map_smul _ _
        simp only [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, smul_assoc, op_one, one_smul] at hr
        exact congrArg Subtype.val hr }
  have hh_mem : ∀ (p : ℤ) (x : X.M), x ∈ X.grading p → hLin x ∈ X.grading (p + (-1)) := fun p x hx ↦ by
    have hk : koszulParity X x ∈ X.grading p := by rw [koszulParity_of_mem X hx]; exact zsmul_mem hx _
    have hc : cut4 (koszulParity X x) ∈ X₄.grading p := by
      have hm := X.smul_mem p 0 _ e₄A hk (rightIdem_mem (P₂.idem_mem P₂.v₄))
      rwa [add_zero] at hm
    have hg := H.map_grading p _ hc
    rwa [sub_eq_add_neg] at hg
  let hEl : E.A := oppEndMk X (-1) hLin hh_mem
  let f₁ : D₁.algebra.Hom E := (rightActHom X).comp (tensorInclLeft D₁.algebra B₂)
  let rB₂ : B₂.Hom E := (rightActHom X).comp (tensorInclRight D₁.algebra B₂)
  let arrowVal : ∀ {i j : Fin n₂}, Q₂.Hom i j → E.A := fun {i j} e ↦
    if h : isPin₂ e = false then rB₂.toAlgebraHom (P₂.liftArrow e h) else hEl
  have hidem_ne : ∀ {i j : Fin n₂}, i ≠ j → P₂.idem i * P₂.idem j = 0 := fun {i j} hij ↦
    P₂.forget_injective (by
      rw [map_mul, map_zero, P₂.forget_idem, P₂.forget_idem, vertexIdempotent_mul_vertexIdempotent_of_ne hij])
  have harrow_left : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), rB₂.toAlgebraHom (P₂.idem j) * arrowVal e = arrowVal e := by
    intro i j e; dsimp only [arrowVal]; split_ifs with h
    · rw [← map_mul]; congr 1; apply P₂.forget_injective
      rw [map_mul, P₂.forget_idem, P₂.forget_liftArrow, vertexIdempotent_mul_ofArrow_self]
    · obtain ⟨rfl, rfl, _⟩ := P₂.isPin_unique e (Bool.eq_true_of_not_eq_false h)
      apply Subtype.ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro x
      letI := X.rmodule
      change hLin (op e₄A • x) = hLin x
      induction x using DirectSum.Decomposition.inductionOn X.grading with
      | zero => rw [smul_zero, map_zero]
      | add u v hu hv => rw [smul_add, map_add, map_add, hu, hv]
      | @homogeneous m x =>
        letI := X.rmodule
        have hxm : op e₄A • x.1 ∈ X.grading m := by
          have := X.smul_mem m 0 x.1 e₄A x.2 (rightIdem_mem (P₂.idem_mem P₂.v₄)); rwa [add_zero] at this
        change (H.toLinearMap (cut4 (koszulParity X (op e₄A • x.1)))).1 =
          (H.toLinearMap (cut4 (koszulParity X x.1))).1
        rw [koszulParity_of_mem X x.2, koszulParity_of_mem X hxm]
        congr 2; apply Subtype.ext
        change op e₄A • ((m.negOnePow : ℤ) • (op e₄A • x.1)) = op e₄A • ((m.negOnePow : ℤ) • x.1)
        rw [show op e₄A • ((m.negOnePow : ℤ) • (op e₄A • x.1)) = (m.negOnePow : ℤ) • (op e₄A • (op e₄A • x.1)) from
            zsmul_comm_rmod X e₄A _ _,
          show op e₄A • ((m.negOnePow : ℤ) • x.1) = (m.negOnePow : ℤ) • (op e₄A • x.1) from
            zsmul_comm_rmod X e₄A _ _,
          ← mul_smul, ← op_mul, ← map_mul, P₂.idem_idem]
  have harrow_right : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), arrowVal e * rB₂.toAlgebraHom (P₂.idem i) = arrowVal e := by
    intro i j e; dsimp only [arrowVal]; split_ifs with h
    · rw [← map_mul]; congr 1; apply P₂.forget_injective
      rw [map_mul, P₂.forget_idem, P₂.forget_liftArrow, ofArrow_mul_vertexIdempotent_self]
    · obtain ⟨rfl, rfl, _⟩ := P₂.isPin_unique e (Bool.eq_true_of_not_eq_false h)
      apply Subtype.ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro x
      exact (H.toLinearMap (cut4 (koszulParity X x))).2
  let pathVal : ∀ {i j : Fin n₂}, Quiver.Path i j → E.A := fun {i _} q ↦
    Quiver.Path.rec (motive := fun _ _ ↦ E.A)
      (rB₂.toAlgebraHom (P₂.idem i)) (fun _ e ih ↦ arrowVal e * ih) q
  have hpath_nil : ∀ i : Fin n₂, pathVal (Quiver.Path.nil (a := i)) = rB₂.toAlgebraHom (P₂.idem i) := fun _ ↦ rfl
  have hpath_cons : ∀ {i j k : Fin n₂} (q : Quiver.Path i j) (e : Q₂.Hom j k),
      pathVal (q.cons e) = arrowVal e * pathVal q := fun _ _ ↦ rfl
  have hpath_left : ∀ {i j : Fin n₂} (q : Quiver.Path i j), rB₂.toAlgebraHom (P₂.idem j) * pathVal q = pathVal q := by
    intro i j q; cases q with
    | nil => rw [hpath_nil, ← map_mul, P₂.idem_idem]
    | cons r e => rw [hpath_cons, ← mul_assoc, harrow_left]
  have hpath_right : ∀ {i j : Fin n₂} (q : Quiver.Path i j), pathVal q * rB₂.toAlgebraHom (P₂.idem i) = pathVal q := by
    intro i j q; induction q with
    | nil => rw [hpath_nil, ← map_mul, P₂.idem_idem]
    | cons r e ih => rw [hpath_cons, mul_assoc, ih]
  let hf₂_alg : pathAlgebra R (Fin n₂) →ₐ[R] E.A :=
    pathLift R (B := E.A) (fun p ↦ pathVal p.2.2)
      (fun {a b c} p q ↦ by
        induction p with
        | nil => rw [hpath_nil, Quiver.Path.comp_nil, hpath_left]
        | cons r e ih =>
          rw [hpath_cons, Quiver.Path.comp_cons, mul_assoc, hpath_cons]
          exact congrArg (arrowVal e * ·) ih)
      (fun {x y} hxy ↦ by
        calc pathVal x.2.2 * pathVal y.2.2
            = (pathVal x.2.2 * rB₂.toAlgebraHom (P₂.idem x.1)) *
                (rB₂.toAlgebraHom (P₂.idem y.2.1) * pathVal y.2.2) := by
              rw [hpath_right, hpath_left]
          _ = pathVal x.2.2 * (rB₂.toAlgebraHom (P₂.idem x.1 * P₂.idem y.2.1)) * pathVal y.2.2 := by
              rw [map_mul, mul_assoc, mul_assoc, ← mul_assoc (rB₂.toAlgebraHom (P₂.idem x.1))]
          _ = 0 := by rw [hidem_ne (Ne.symm hxy), map_zero, mul_zero, zero_mul])
      (by
        have hfin : Fintype.ofFinite (Fin n₂) = Fin.fintype n₂ := Subsingleton.elim _ _
        rw [hfin]
        simp only [hpath_nil, ← map_sum]
        have hsum : ∑ i : Fin n₂, P₂.idem i = 1 := P₂.forget_injective (by
          rw [map_sum, map_one]
          simp only [P₂.forget_idem, ← one_def])
        rw [hsum, map_one])
  have hpath_mem : ∀ {i j : Fin n₂} (q : Quiver.Path i j), pathVal q ∈ E.grading (q.addWeight D₂.degree) := by
    intro i j q; induction q with
    | nil =>
      rw [hpath_nil, Quiver.Path.addWeight_nil]
      exact rB₂.map_grading 0 _ (P₂.idem_mem _)
    | cons r e ih =>
      rw [hpath_cons, Quiver.Path.addWeight_cons]
      have he : arrowVal e ∈ E.grading (D₂.degree e) := by
        dsimp only [arrowVal]; split_ifs with h
        · exact rB₂.map_grading _ _ (P₂.liftArrow_mem e h)
        · obtain ⟨rfl, rfl, heq⟩ := P₂.isPin_unique e (Bool.eq_true_of_not_eq_false h)
          dsimp only at heq; subst heq; rw [P₂.η_deg]; exact hh_mem
      have hm := SetLike.mul_mem_graded he ih
      rwa [add_comm] at hm
  have hf₂_pinFree : ∀ {i j : Fin n₂} (q : Quiver.Path i j) (hq : pinCount isPin₂ q = 0),
      hf₂_alg (ofPath ⟨i, j, q⟩) = rB₂.toAlgebraHom (P₂.liftPath q hq) := by
    intro i j q hq; rw [pathLift_ofPath]
    induction q with
    | nil =>
      rw [hpath_nil]; congr 1; apply P₂.forget_injective
      rw [P₂.forget_liftPath, P₂.forget_idem, vertexIdempotent_eq_ofPath]
    | cons r e ih =>
      have hq' := hq
      rw [pinCount_cons, Nat.add_eq_zero] at hq
      have hef : isPin₂ e = false := by cases he : isPin₂ e <;> simp [he] at hq ⊢
      have hlp : P₂.liftPath (r.cons e) hq' = P₂.liftArrow e hef * P₂.liftPath r hq.2 := by
        apply P₂.forget_injective
        rw [P₂.forget_liftPath, map_mul, P₂.forget_liftArrow, P₂.forget_liftPath]
        exact ofPath_cons_eq r e
      rw [hpath_cons, ih hq.2, hlp, map_mul]
      congr 1; simp only [arrowVal, hef, ↓reduceDIte]
  have hf₂_forget : ∀ z : B₂.A, hf₂_alg (P₂.forget.toAlgebraHom z) = rB₂.toAlgebraHom z := by
    intro z
    let y : pathAlgebra R (Fin n₂) := P₂.forget.toAlgebraHom z
    let repr := (pathAlgebraBasis R (Fin n₂)).repr y
    have hy_eq : y = ∑ p ∈ repr.support.attach, repr p.1 • ofPath p.1 := by
      have hsr : Finsupp.sum repr (fun p c ↦ c • pathAlgebraBasis R (Fin n₂) p) = y := by
        rw [← Finsupp.linearCombination_apply]; exact (pathAlgebraBasis R (Fin n₂)).linearCombination_repr y
      rw [Finsupp.sum] at hsr
      refine hsr.symm.trans ((Finset.sum_attach repr.support _).symm.trans ?_)
      exact Finset.sum_congr rfl fun p _ ↦ by
        change repr p.1 • pathAlgebraBasis R (Fin n₂) p.1 = repr p.1 • ofPath p.1
        rw [coe_pathAlgebraBasis]
    have hpf : ∀ p ∈ repr.support, pinCount isPin₂ p.2.2 = 0 := P₂.forget_isPinFree z
    let z' : B₂.A := ∑ p ∈ repr.support.attach, repr p.1 • P₂.liftPath p.1.2.2 (hpf p.1 p.2)
    have hzz : z = z' := P₂.forget_injective (by
      change y = P₂.forget.toAlgebraHom z'
      rw [hy_eq, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, P₂.forget_liftPath])
    change hf₂_alg y = rB₂.toAlgebraHom z
    rw [hzz, hy_eq, map_sum, map_sum]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [map_smul, map_smul, hf₂_pinFree p.1.2.2 (hpf p.1 p.2)]
  have hf₂_d_eta : E.d hEl = rB₂.toAlgebraHom P₂.b := by
    have hbl : P₂.idem P₂.v₄ * P₂.b = P₂.b := P₂.forget_injective (by
      rw [map_mul, P₂.forget_idem, P₂.forget_b]; exact D₂.boundary_left P₂.η)
    apply Subtype.ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro x
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero => exact (map_zero _).trans (X.rmodule.smul_zero _).symm
    | add u v hu hv => exact (map_add _ u v).trans ((congrArg₂ (· + ·) hu hv).trans (X.rmodule.smul_add _ u v).symm)
    | @homogeneous p x =>
      change oppEndDRaw X hLin x.1 = X.rmodule.smul (op ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b)) x.1
      rw [oppEndDRaw_of_mem X hLin x.2]
      have hx_h : hLin x.1 = (p.negOnePow : ℤ) • (H.toLinearMap (cut4 x.1)).1 := by
        change (H.toLinearMap (cut4 (koszulParity X x.1))).1 = _
        rw [koszulParity_of_mem X x.2, map_zsmul, map_zsmul]; rfl
      have hdx_h : hLin (X.d x.1) = -((p.negOnePow : ℤ) • (H.toLinearMap (cut4 (X.d x.1))).1) := by
        change (H.toLinearMap (cut4 (koszulParity X (X.d x.1)))).1 = _
        rw [koszulParity_of_mem X (X.d_mem p x.1 x.2), sgn_add_es, Int.negOnePow_one,
          Units.val_neg, Units.val_one, mul_neg_one, neg_smul, map_neg, map_neg, map_zsmul, map_zsmul]; rfl
      have hcut_d : cut4 (X.d x.1) = X₄.d (cut4 x.1) := by
        apply Subtype.ext
        have hde₄ : A.d e₄A = 0 := ((tensorInclRight D₁.algebra B₂).map_d (P₂.idem P₂.v₄)).symm.trans
          (by rw [P₂.idem_d, map_zero])
        letI := X.rmodule
        change op e₄A • X.d x.1 = X.d (op e₄A • x.1)
        rw [X.leibniz p 0 x.1 e₄A x.2 (rightIdem_mem (P₂.idem_mem P₂.v₄)), hde₄,
          MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
      have hheq : ((pinBdryMap P₁ P₂ X).toFun (cut4 x.1)).1 =
          X.d (H.toLinearMap (cut4 x.1)).1 + (H.toLinearMap (X₄.d (cut4 x.1))).1 := by
        have h := congrArg Subtype.val (H.homotopy_eq (cut4 x.1))
        change _ - 0 = X.d (H.toLinearMap (cut4 x.1)).1 + (H.toLinearMap (X₄.d (cut4 x.1))).1 at h
        rwa [sub_zero] at h
      rw [hx_h, hdx_h, map_zsmul, sub_neg_eq_add, hcut_d, ← smul_add, smul_smul, sgn_sq_es,
        one_zsmul, ← hheq]
      letI := X.rmodule
      change op ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b) • (op e₄A • x.1) =
        op ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b) • x.1
      rw [← mul_smul, ← op_mul, ← map_mul, hbl]
  let f₂ : D₂.algebra.Hom E :=
    { toAlgebraHom := hf₂_alg
      map_grading := fun m y hy ↦ by
        change y ∈ gradeBy R D₂.degree m at hy
        rw [gradeBy_eq_span_image_basis] at hy
        refine Submodule.span_induction
          (p := fun u _ ↦ hf₂_alg u ∈ E.grading m)
          ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
          (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hy
        rintro _ ⟨p, hp, rfl⟩
        rw [coe_pathAlgebraBasis, pathLift_ofPath, ← hp]
        exact hpath_mem p.2.2
      map_d := fun y ↦ by
        induction y using induction_linear with
        | zero => rw [map_zero, map_zero, map_zero]
        | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
        | single p c =>
        rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, map_smul]; congr 1
        rcases p with ⟨i, j, q⟩
        induction q with
        | nil =>
          have hd0 : D₂.algebra.d (ofPath ⟨i, i, Quiver.Path.nil⟩) = 0 := by
            rw [← vertexIdempotent_eq_ofPath, ← P₂.forget_idem, ← P₂.forget.map_d, P₂.idem_d, map_zero]
          rw [hd0, map_zero, pathLift_ofPath, hpath_nil, ← rB₂.map_d, P₂.idem_d, map_zero]
        | cons r e ih =>
          have hcons : (ofPath ⟨i, _, r.cons e⟩ : pathAlgebra R (Fin n₂)) = ofArrow e * ofPath ⟨i, _, r⟩ :=
            ofPath_cons_eq r e
          have harrow_d : hf₂_alg (D₂.algebra.d (ofArrow e)) = E.d (hf₂_alg (ofArrow e)) := by
            have hd_e : D₂.algebra.d (ofArrow e) = D₂.boundary e :=
              liftDerivation_ofArrow R D₂.degree D₂.boundary D₂.boundary_right e
            have hf_e : hf₂_alg (ofArrow e) = arrowVal e := by
              rw [ofArrow_eq_ofPath, pathLift_ofPath]
              exact harrow_right e
            rw [hd_e, hf_e]; dsimp only [arrowVal]; split_ifs with h
            · have hbd : D₂.boundary e = P₂.forget.toAlgebraHom (B₂.d (P₂.liftArrow e h)) := by
                rw [P₂.forget.map_d, P₂.forget_liftArrow, ← hd_e]
              rw [hbd, hf₂_forget, rB₂.map_d]
            · obtain ⟨rfl, rfl, heq⟩ := P₂.isPin_unique e (Bool.eq_true_of_not_eq_false h)
              dsimp only at heq; subst heq; rw [← P₂.forget_b, hf₂_forget, hf₂_d_eta]
          have he_mem_D : ofArrow e ∈ D₂.algebra.grading (D₂.degree e) :=
            ofArrow_mem_gradeBy D₂.degree e
          have hr_mem_D : ofPath ⟨i, _, r⟩ ∈ D₂.algebra.grading (r.addWeight D₂.degree) :=
            ofPath_mem_gradeBy D₂.degree ⟨i, _, r⟩
          have he_mem_E : hf₂_alg (ofArrow e) ∈ E.grading (D₂.degree e) := by
            rw [ofArrow_eq_ofPath, pathLift_ofPath]
            have := hpath_mem (Quiver.Path.nil.cons e)
            rwa [Quiver.Path.addWeight_cons, Quiver.Path.addWeight_nil, zero_add] at this
          have hr_mem_E : hf₂_alg (ofPath ⟨i, _, r⟩) ∈ E.grading (r.addWeight D₂.degree) := by
            rw [pathLift_ofPath]; exact hpath_mem r
          rw [hcons, D₂.algebra.leibniz _ _ _ _ he_mem_D hr_mem_D, map_add, map_mul, map_zsmul, map_mul,
            map_mul, E.leibniz _ _ _ _ he_mem_E hr_mem_E, harrow_d, ih] }
  have hh_comm_B₁ : ∀ (m : ℤ) (b₁ : B₁.A), b₁ ∈ B₁.grading m →
      hEl * f₁.toAlgebraHom (P₁.forget.toAlgebraHom b₁) =
        ((m * (-1)).negOnePow : ℤ) • (f₁.toAlgebraHom (P₁.forget.toAlgebraHom b₁) * hEl) := by
    intro m b₁ hb₁
    apply Subtype.ext; apply MulOpposite.unop_injective; apply LinearMap.ext; intro x
    let a₁ : A.A := (tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom b₁)
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero =>
      exact (by change X.rmodule.smul (op a₁) (hLin 0) = ((m * (-1)).negOnePow : ℤ) • hLin (X.rmodule.smul (op a₁) 0)
                rw [map_zero, show X.rmodule.smul (op a₁) 0 = 0 from X.rmodule.smul_zero _, map_zero, smul_zero])
    | add u v hu hv =>
      change X.rmodule.smul (op a₁) (hLin (u + v)) = ((m * (-1)).negOnePow : ℤ) • hLin (X.rmodule.smul (op a₁) (u + v))
      rw [map_add, show X.rmodule.smul (op a₁) (u + v) = X.rmodule.smul (op a₁) u + X.rmodule.smul (op a₁) v from
          X.rmodule.smul_add _ _ _, map_add, smul_add]
      exact (X.rmodule.smul_add _ _ _).trans (congrArg₂ (· + ·) hu hv)
    | @homogeneous p x =>
      change X.rmodule.smul (op a₁) (hLin x.1) = ((m * (-1)).negOnePow : ℤ) • hLin (X.rmodule.smul (op a₁) x.1)
      have ha₁_mem : a₁ ∈ A.grading m := (tensorInclLeft D₁.algebra B₂).map_grading m _ (P₁.forget.map_grading m b₁ hb₁)
      have hxa_mem : X.rmodule.smul (op a₁) x.1 ∈ X.grading (p + m) := X.smul_mem p m x.1 a₁ x.2 ha₁_mem
      have hcut_comm : X₄.rmodule.smul (op b₁) (cut4 x.1) = cut4 (X.rmodule.smul (op a₁) x.1) := by
        apply Subtype.ext; letI := X.rmodule
        change op a₁ • (op e₄A • x.1) = op e₄A • (op a₁ • x.1)
        rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul]
        have hc := tensorInclRight_mul_left_comm' R (P₁.forget.map_grading m b₁ hb₁) (P₂.idem_mem P₂.v₄)
        rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
        exact congrArg (fun t : A.A ↦ op t • x.1) hc
      have hH_lin : X.rmodule.smul (op a₁) (H.toLinearMap (cut4 x.1)).1 =
          (H.toLinearMap (cut4 (X.rmodule.smul (op a₁) x.1))).1 := by
        rw [← hcut_comm]; exact (congrArg Subtype.val (H.toLinearMap.map_smul (op b₁) (cut4 x.1))).symm
      have hlhs : hLin x.1 = (p.negOnePow : ℤ) • (H.toLinearMap (cut4 x.1)).1 := by
        change (H.toLinearMap (cut4 (koszulParity X x.1))).1 = _
        rw [koszulParity_of_mem X x.2, map_zsmul, map_zsmul]; rfl
      have hrhs : hLin (X.rmodule.smul (op a₁) x.1) = ((p + m).negOnePow : ℤ) • (H.toLinearMap (cut4 (X.rmodule.smul (op a₁) x.1))).1 := by
        change (H.toLinearMap (cut4 (koszulParity X (X.rmodule.smul (op a₁) x.1)))).1 = _
        rw [koszulParity_of_mem X hxa_mem, map_zsmul, map_zsmul]; rfl
      rw [hlhs, hrhs, zsmul_comm_rmod X a₁, hH_lin, smul_smul]
      congr 1
      rw [← sgn_add_es, show m * (-1) + (p + m) = p by ring]
  refine shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) f₁ f₂ ?_
  intro p q hpq
  rcases hpq with hp | hq
  · let b₁ := P₁.liftPath p.2.2 hp
    have hb₁_mem : b₁ ∈ B₁.grading (p.2.2.addWeight D₁.degree) := P₁.liftPath_mem p.2.2 hp
    have hp_eq : ofPath p = P₁.forget.toAlgebraHom b₁ := (P₁.forget_liftPath p.2.2 hp).symm
    rw [hp_eq]
    rcases q with ⟨i, j, q⟩
    induction q with
    | nil =>
      rw [Quiver.Path.addWeight_nil, mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul]
      change hf₂_alg (ofPath ⟨i, i, Quiver.Path.nil⟩) * f₁.toAlgebraHom (P₁.forget.toAlgebraHom b₁) =
        f₁.toAlgebraHom (P₁.forget.toAlgebraHom b₁) * hf₂_alg (ofPath ⟨i, i, Quiver.Path.nil⟩)
      rw [pathLift_ofPath, hpath_nil]
      change (rightActHom X).toAlgebraHom _ * (rightActHom X).toAlgebraHom _ =
        (rightActHom X).toAlgebraHom _ * (rightActHom X).toAlgebraHom _
      rw [← map_mul, ← map_mul]
      have hc := tensorInclRight_mul_left_comm' R (P₁.forget.map_grading _ b₁ hb₁_mem) (P₂.idem_mem i)
      rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc
      exact congrArg (rightActHom X).toAlgebraHom hc
    | cons r e ih =>
      have hcons : (ofPath ⟨i, _, r.cons e⟩ : pathAlgebra R (Fin n₂)) = ofArrow e * ofPath ⟨i, _, r⟩ :=
        ofPath_cons_eq r e
      have he_comm : f₂.toAlgebraHom (ofArrow e) * f₁.toAlgebraHom (P₁.forget.toAlgebraHom b₁) =
          ((p.2.2.addWeight D₁.degree * D₂.degree e).negOnePow : ℤ) •
            (f₁.toAlgebraHom (P₁.forget.toAlgebraHom b₁) * f₂.toAlgebraHom (ofArrow e)) := by
        have hfe : f₂.toAlgebraHom (ofArrow e) = arrowVal e := by
          change hf₂_alg (ofArrow e) = _
          rw [ofArrow_eq_ofPath, pathLift_ofPath]
          exact harrow_right e
        rw [hfe]; dsimp only [arrowVal]; split_ifs with h
        · change (rightActHom X).toAlgebraHom _ * (rightActHom X).toAlgebraHom _ =
            _ • ((rightActHom X).toAlgebraHom _ * (rightActHom X).toAlgebraHom _)
          rw [← map_mul, ← map_mul]
          exact (congrArg (rightActHom X).toAlgebraHom (tensorInclRight_mul_left_comm' R
            (P₁.forget.map_grading _ _ hb₁_mem) (P₂.liftArrow_mem e h))).trans (map_zsmul _ _ _)
        · obtain ⟨rfl, rfl, heq⟩ := P₂.isPin_unique e (Bool.eq_true_of_not_eq_false h)
          dsimp only at heq; subst heq; rw [P₂.η_deg]; exact hh_comm_B₁ _ b₁ hb₁_mem
      rw [hcons, map_mul, mul_assoc, ih, mul_smul_comm, ← mul_assoc, he_comm, smul_mul_assoc,
        smul_smul, ← sgn_add_es, Quiver.Path.addWeight_cons, mul_add, add_comm, mul_assoc]
  · let b₂ := P₂.liftPath q.2.2 hq
    have hb₂_mem : b₂ ∈ B₂.grading (q.2.2.addWeight D₂.degree) := P₂.liftPath_mem q.2.2 hq
    have hfq : f₂.toAlgebraHom (ofPath q) = rB₂.toAlgebraHom b₂ := hf₂_pinFree q.2.2 hq
    rw [hfq]
    change (rightActHom X).toAlgebraHom _ * (rightActHom X).toAlgebraHom _ =
      _ • ((rightActHom X).toAlgebraHom _ * (rightActHom X).toAlgebraHom _)
    rw [← map_mul, ← map_mul]
    have hp_mem : ofPath p ∈ D₁.algebra.grading (p.2.2.addWeight D₁.degree) :=
      ofPath_mem_gradeBy D₁.degree p
    have hc := tensorInclRight_mul_left_comm' R hp_mem hb₂_mem
    exact (congrArg (rightActHom X).toAlgebraHom hc).trans (map_zsmul _ _ _)

/-- The extended right DG `shuffleDGA2 D₁ D₂`-module associated to `X` and `H`. -/
def extendByPin {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (X : DifferentialGradedModule.{0, 0, 0} (D₁.algebra.tensorProduct B₂))
    (H : Homotopy (pinBdryMap P₁ P₂ X) 0) :
    DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂) :=
  modOfOppEndHom X (extendByPinHom hpf₁ hpf₂ P₁ P₂ X H)

/-- Cut a module element into `X · (1 ⊗ e₄)`. -/
def cut4Map {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (X : DifferentialGradedModule.{0, 0, 0} (D₁.algebra.tensorProduct B₂)) :
    X.M →ₗ[R] (tensorCornerMod P₁.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄)
      (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) X).M where
  toFun x := ⟨X.rmodule.smul (op ((tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₄))) x, by
    let e₄A := (tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₄)
    letI := X.rmodule; change op e₄A • (op e₄A • x) = op e₄A • x
    rw [← mul_smul, ← op_mul, ← map_mul, P₂.idem_idem]⟩
  map_add' x y := Subtype.ext (X.rmodule.smul_add _ x y)
  map_smul' r x := Subtype.ext (rmod_smul_comm_R X _ r x)

lemma shuffleLiftPair2_inclL2_apply {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) (hcomm)
    (u : D₁.algebra.A) :
    (shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) f₁ f₂ hcomm).toAlgebraHom
      ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom u) = f₁.toAlgebraHom u :=
  congrArg (fun g : D₁.algebra.Hom E ↦ g.toAlgebraHom u)
    (shuffleLiftPair2_comp_inclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ f₁ f₂ hcomm)

lemma shuffleLiftPair2_inclR2_apply {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    (D₁ : QuiverDGData R (n := n₁)) (D₂ : QuiverDGData R (n := n₂))
    (isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool) (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {E : DifferentialGradedAlgebra.{0, 0} R} (f₁ : D₁.algebra.Hom E) (f₂ : D₂.algebra.Hom E) (hcomm)
    (v : D₂.algebra.A) :
    (shuffleLiftPair2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) f₁ f₂ hcomm).toAlgebraHom
      ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom v) = f₂.toAlgebraHom v :=
  congrArg (fun g : D₂.algebra.Hom E ↦ g.toAlgebraHom v)
    (shuffleLiftPair2_comp_inclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ f₁ f₂ hcomm)

/-- Restriction of `extendByPin` along `shufInclA` is strictly isomorphic to `X` (identity on `X.M`). -/
lemma extendByPinHom_comp_shufInclA {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (X : DifferentialGradedModule.{0, 0, 0} (D₁.algebra.tensorProduct B₂))
    (H : Homotopy (pinBdryMap P₁ P₂ X) 0)
    (a : (D₁.algebra.tensorProduct B₂).A) :
    (extendByPinHom hpf₁ hpf₂ P₁ P₂ X H).toAlgebraHom
        ((shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂).toAlgebraHom a) =
      (rightActHom X).toAlgebraHom a := by
  let A := D₁.algebra.tensorProduct B₂
  let ofA := GradedTensorProduct.of R D₁.algebra.grading B₂.grading
  obtain ⟨t, rfl⟩ := ofA.surjective a
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul u v =>
    dsimp only [ofA]
    rw [shufInclA_tmul D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ u v, map_mul]
    have hL : (extendByPinHom hpf₁ hpf₂ P₁ P₂ X H).toAlgebraHom
        ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom u) =
        ((rightActHom X).comp (tensorInclLeft D₁.algebra B₂)).toAlgebraHom u := by
      dsimp only [extendByPinHom]
      exact shuffleLiftPair2_inclL2_apply D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ _ _ _ u
    have hR : (extendByPinHom hpf₁ hpf₂ P₁ P₂ X H).toAlgebraHom
        ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (P₂.forget.toAlgebraHom v)) =
        ((rightActHom X).comp (tensorInclRight D₁.algebra B₂)).toAlgebraHom v := by
      dsimp only [extendByPinHom]
      refine (shuffleLiftPair2_inclR2_apply D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ _ _ _ (P₂.forget.toAlgebraHom v)).trans ?_
      change _ = ((rightActHom X).comp (tensorInclRight D₁.algebra B₂)).toAlgebraHom v
      have hpf : ∀ p ∈ ((pathAlgebraBasis R (Fin n₂)).repr (P₂.forget.toAlgebraHom v)).support,
          pinCount isPin₂ p.2.2 = 0 := P₂.forget_isPinFree v
      let repr := (pathAlgebraBasis R (Fin n₂)).repr (P₂.forget.toAlgebraHom v)
      have hv_eq : P₂.forget.toAlgebraHom v = ∑ p ∈ repr.support.attach, repr p.1 • ofPath p.1 := by
        have hsr : Finsupp.sum repr (fun p c ↦ c • pathAlgebraBasis R (Fin n₂) p) = P₂.forget.toAlgebraHom v := by
          rw [← Finsupp.linearCombination_apply]; exact (pathAlgebraBasis R (Fin n₂)).linearCombination_repr _
        rw [Finsupp.sum] at hsr
        refine hsr.symm.trans ((Finset.sum_attach repr.support _).symm.trans ?_)
        exact Finset.sum_congr rfl fun p _ ↦ by
          change repr p.1 • pathAlgebraBasis R (Fin n₂) p.1 = repr p.1 • ofPath p.1
          rw [coe_pathAlgebraBasis]
      let v' : B₂.A := ∑ p ∈ repr.support.attach, repr p.1 • P₂.liftPath p.1.2.2 (hpf p.1 p.2)
      have hvv : v = v' := P₂.forget_injective (by
        rw [hv_eq, map_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, P₂.forget_liftPath])
      rw [hv_eq, map_sum]
      conv_rhs => rw [hvv, map_sum]
      refine Finset.sum_congr rfl fun ⟨⟨i, j, q⟩, hp⟩ _ ↦ ?_
      rw [map_smul, map_smul, pathLift_ofPath]; congr 1
      have hq := hpf ⟨i, j, q⟩ hp
      have hgen : ∀ (hEl : (oppEndDGA X).A) {i j : Fin n₂} (q : Quiver.Path i j) (hq : pinCount isPin₂ q = 0),
          Quiver.Path.rec (motive := fun _ _ ↦ (oppEndDGA X).A)
            (((rightActHom X).comp (tensorInclRight D₁.algebra B₂)).toAlgebraHom (P₂.idem i))
            (fun _ e ih ↦ (if h : isPin₂ e = false then
                ((rightActHom X).comp (tensorInclRight D₁.algebra B₂)).toAlgebraHom (P₂.liftArrow e h)
              else hEl) * ih) q =
          ((rightActHom X).comp (tensorInclRight D₁.algebra B₂)).toAlgebraHom (P₂.liftPath q hq) := by
        intro hEl i j q hq
        induction q with
        | nil =>
          exact congrArg ((rightActHom X).comp (tensorInclRight D₁.algebra B₂)).toAlgebraHom
            (P₂.forget_injective (by rw [P₂.forget_liftPath, P₂.forget_idem, vertexIdempotent_eq_ofPath]))
        | cons r e ih =>
          have hq' := hq
          rw [pinCount_cons, Nat.add_eq_zero] at hq
          have hef : isPin₂ e = false := by cases he : isPin₂ e <;> simp [he] at hq ⊢
          have hlp : P₂.liftPath (r.cons e) hq' = P₂.liftArrow e hef * P₂.liftPath r hq.2 := by
            apply P₂.forget_injective
            rw [P₂.forget_liftPath, map_mul, P₂.forget_liftArrow, P₂.forget_liftPath]
            exact ofPath_cons_eq r e
          rw [hlp, map_mul]
          exact congrArg₂ (· * ·) (by simp only [hef, ↓reduceDIte]) (ih hq.2)
      exact hgen _ q hq
    rw [hL, hR]
    change (rightActHom X).toAlgebraHom _ * (rightActHom X).toAlgebraHom _ = (rightActHom X).toAlgebraHom _
    rw [← map_mul]; congr 1
    letI : Module R D₁.algebra.A := D₁.algebra.isAlg.toModule
    exact tensorInclLeft_mul_right D₁.algebra B₂ u v

/-- Strict isomorphism `restrictScalars (shufInclA ...) (extendByPin ... X H) ≅ X`. -/
def extendByPin_restrictA_iso {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (X : DifferentialGradedModule.{0, 0, 0} (D₁.algebra.tensorProduct B₂))
    (H : Homotopy (pinBdryMap P₁ P₂ X) 0) :
    restrictScalars (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)
      (extendByPin hpf₁ hpf₂ P₁ P₂ X H) ≅ X where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun x a ↦ congrArg (fun f : (oppEndDGA X).A ↦ f.1.unop x)
        (extendByPinHom_comp_shufInclA hpf₁ hpf₂ P₁ P₂ X H a)
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun x a ↦ (congrArg (fun f : (oppEndDGA X).A ↦ f.1.unop x)
        (extendByPinHom_comp_shufInclA hpf₁ hpf₂ P₁ P₂ X H a)).symm
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Action of `shufEta` on `extendByPin`. -/
lemma extendByPin_eta_act {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (X : DifferentialGradedModule.{0, 0, 0} (D₁.algebra.tensorProduct B₂))
    (H : Homotopy (pinBdryMap P₁ P₂ X) 0) (x : X.M) :
    (extendByPin hpf₁ hpf₂ P₁ P₂ X H).rmodule.smul
        (op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)) x =
      (H.toLinearMap (cut4Map P₁ P₂ X (koszulParity X x))).1 := by
  change ((extendByPinHom hpf₁ hpf₂ P₁ P₂ X H).toAlgebraHom
    ((shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (ofArrow P₂.η))).1.unop x = _
  dsimp only [extendByPinHom]
  rw [shuffleLiftPair2_inclR2_apply D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂]
  rw [ofArrow_eq_ofPath]
  change ((pathLift R _ _ _ _ (ofPath ⟨_, _, Quiver.Path.nil.cons P₂.η⟩)) : (oppEndDGA X).A).1.unop x = _
  rw [pathLift_ofPath]
  simp only [P₂.η_pin, Bool.true_eq_false, ↓reduceDIte]
  exact (H.toLinearMap (cut4Map P₁ P₂ X (koszulParity X x))).2

/-- For any `S`-module `Z`, the action of `shufEta` gives a canonical null-homotopy of
`pinBdryMap P₁ P₂ (restrictScalars (shufInclA ...) Z)`. -/
def etaHomotopy {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (Z : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    Homotopy (pinBdryMap P₁ P₂ (restrictScalars (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) Z)) 0 := by
  let S := shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let η := shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let Z₄ := tensorCornerMod P₁.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄)
    (restrictScalars φ Z)
  let Z₅ := tensorCornerMod P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅)
    (restrictScalars φ Z)
  have hφ_e₅ : φ.toAlgebraHom ((tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₅)) =
      shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅ := by
    have h := shufInclA_tmul D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ 1 (P₂.idem P₂.v₅)
    rw [map_one, one_mul, P₂.forget_idem] at h
    exact (congrArg φ.toAlgebraHom (by
      have h1 := tensorInclLeft_mul_right D₁.algebra B₂ 1 (P₂.idem P₂.v₅)
      rw [map_one, one_mul] at h1; exact h1)).trans h
  have hφ_b : φ.toAlgebraHom ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b) = S.d η := by
    have h := shufInclA_tmul D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ 1 P₂.b
    rw [map_one, one_mul, P₂.forget_b] at h
    have h1 := tensorInclLeft_mul_right D₁.algebra B₂ 1 P₂.b
    rw [map_one, one_mul] at h1
    refine ((congrArg φ.toAlgebraHom h1).trans h).trans ?_
    have hd_eta : D₂.algebra.d (ofArrow P₂.η) = D₂.boundary P₂.η :=
      liftDerivation_ofArrow R D₂.degree D₂.boundary D₂.boundary_right P₂.η
    rw [← hd_eta]; exact (shuffleInclR2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_d (ofArrow P₂.η)
  refine
    { toLinearMap :=
        { toFun := fun z ↦ ⟨Z.rmodule.smul (op η) (koszulParity Z z.1), by
            letI := Z.rmodule
            let zv : Z.M := z.1
            have hzL : op (φ.toAlgebraHom ((tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₅))) •
                (op η • koszulParity Z zv) = op η • koszulParity Z zv := by
              rw [hφ_e₅, ← mul_smul, ← op_mul, shufEta_mul_e5]
            exact hzL⟩
          map_add' := fun x y ↦ Subtype.ext (by
            change Z.rmodule.smul (op η) (koszulParity Z (x.1 + y.1)) =
              Z.rmodule.smul (op η) (koszulParity Z x.1) + Z.rmodule.smul (op η) (koszulParity Z y.1)
            rw [map_add]; exact Z.rmodule.smul_add _ _ _)
          map_smul' := fun a z ↦ Subtype.ext (by
            let b := a.unop
            have hφ_L : ∀ c : B₁.A, φ.toAlgebraHom ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom c)) =
                (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (P₁.forget.toAlgebraHom c) := fun c ↦ by
              have h := shufInclA_tmul D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ (P₁.forget.toAlgebraHom c) 1
              rw [map_one, map_one, mul_one] at h
              have h1 := tensorInclLeft_mul_right D₁.algebra B₂ (P₁.forget.toAlgebraHom c) 1
              rw [map_one, mul_one] at h1
              exact (congrArg φ.toAlgebraHom h1).trans h
            letI := Z.rmodule
            let zv : Z.M := z.1
            change op η • koszulParity Z (op (φ.toAlgebraHom ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom b))) • zv) =
              op (φ.toAlgebraHom ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom b))) • (op η • koszulParity Z zv)
            rw [hφ_L]
            induction zv using DirectSum.Decomposition.inductionOn Z.grading with
            | zero => simp [map_zero, smul_zero]
            | add u₁ u₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]
            | @homogeneous q u =>
              induction b using DirectSum.Decomposition.inductionOn B₁.grading with
              | zero => simp [map_zero, MulOpposite.op_zero]
              | add b₁ b₂ h₁ h₂ => simp only [map_add, MulOpposite.op_add, add_smul, map_add, smul_add, h₁, h₂]
              | @homogeneous m b =>
                have hfb : P₁.forget.toAlgebraHom b.1 ∈ D₁.algebra.grading m := P₁.forget.map_grading m b.1 b.2
                let Lb := (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (P₁.forget.toAlgebraHom b.1)
                have hLb : Lb ∈ S.grading m :=
                  (shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).map_grading m _ hfb
                change op η • koszulParity Z (op Lb • u.1) = op Lb • (op η • koszulParity Z u.1)
                rw [koszulParity_of_mem Z (Z.smul_mem q m u.1 Lb u.2 hLb), koszulParity_of_mem Z u.2,
                  show op η • (((q + m).negOnePow : ℤ) • (op Lb • u.1)) = ((q + m).negOnePow : ℤ) • (op η • (op Lb • u.1)) from
                    zsmul_comm_rmod Z η _ _,
                  show op η • ((q.negOnePow : ℤ) • u.1) = (q.negOnePow : ℤ) • (op η • u.1) from
                    zsmul_comm_rmod Z η _ _,
                  show op Lb • ((q.negOnePow : ℤ) • (op η • u.1)) = (q.negOnePow : ℤ) • (op Lb • (op η • u.1)) from
                    zsmul_comm_rmod Z Lb _ _,
                  ← mul_smul, ← mul_smul, ← op_mul, ← op_mul]
                have hcomm := shuffleInclL2_comm_R2 D₁ D₂ isPin₁ isPin₂ (hpf₁ := hpf₁) (hpf₂ := hpf₂) hfb
                  (by change ofArrow P₂.η ∈ D₂.algebra.grading (-1); rw [← P₂.η_deg]; exact ofArrow_mem_gradeBy D₂.degree P₂.η)
                  (Or.inl (P₁.forget_isPinFree b.1))
                have hcomm' : η * Lb = ((m * (-1)).negOnePow : ℤ) • (Lb * η) := hcomm
                rw [hcomm', MulOpposite.op_smul, smul_assoc, smul_smul, ← sgn_add_es]
                congr 1; rw [show q + m * (-1) = q - m by ring, show q + m = (q - m) + (m + m) by ring,
                  sgn_add_es (q - m) (m + m), Int.negOnePow_even _ ⟨m, rfl⟩, Units.val_one, mul_one]) }
      map_grading := fun p z hz ↦ by
        have hk : koszulParity Z z.1 ∈ Z.grading p := by rw [koszulParity_of_mem Z hz]; exact zsmul_mem hz _
        have hm := Z.smul_mem p (-1) _ η hk (shufEta_mem D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)
        rwa [← sub_eq_add_neg] at hm
      homotopy_eq := fun z ↦ Subtype.ext (by
        letI := Z.rmodule
        let zv : Z.M := z.1
        change op (φ.toAlgebraHom ((tensorInclRight D₁.algebra B₂).toAlgebraHom P₂.b)) • zv - (0 : Z.M) =
          Z.d (op η • koszulParity Z zv) + op η • koszulParity Z (Z.d zv)
        rw [sub_zero, hφ_b]
        induction zv using DirectSum.Decomposition.inductionOn Z.grading with
        | zero => simp [map_zero]
        | add u₁ u₂ h₁ h₂ => simp only [smul_add, map_add, h₁, h₂]; abel
        | @homogeneous q u =>
          rw [koszulParity_of_mem Z u.2, koszulParity_of_mem Z (Z.d_mem q u.1 u.2),
            smul_comm (op η), smul_comm (op η), map_zsmul,
            Z.leibniz q (-1) u.1 η u.2 (shufEta_mem D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂),
            smul_add, smul_smul, sgn_sq_es, one_zsmul, sgn_add_es, Int.negOnePow_one,
            Units.val_neg, Units.val_one, mul_neg_one, neg_smul, add_right_comm, add_neg_cancel, zero_add]) }

/-- Functoriality of `tensorCornerMod` on strict DG maps. -/
def tensorCornerMap {D₁ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (fg : B₁.Hom D₁) (e : B₂.A) (he : e ∈ B₂.grading 0) (hid : e * e = e) (hd : B₂.d e = 0)
    {X Y : DifferentialGradedModule.{0, 0, 0} (D₁.tensorProduct B₂)} (f : X ⟶ Y) :
    tensorCornerMod fg e he hid hd X ⟶ tensorCornerMod fg e he hid hd Y where
  toFun :=
    { toFun := fun x ↦ ⟨f.toFun x.1, by
        exact (f.map_smul x.1 ((tensorInclRight D₁ B₂).toAlgebraHom e)).symm.trans (congrArg f.toFun x.2)⟩
      map_add' := fun x y ↦ Subtype.ext (f.toFun.map_add x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (f.toFun.map_smul r x.1) }
  map_smul := fun x a ↦ Subtype.ext (f.map_smul x.1 _)
  map_grading := fun p x hx ↦ f.map_grading p x.1 hx
  map_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun f.map_d x.1)

/-- The obstruction DG `B₁`-module morphism `shift W₄ 1 ⟶ Z₅` measuring the failure of `H` to match
`etaHomotopy Z` across a strict `A`-linear map `f : W ⟶ restrictScalars φ Z`. -/
def pinObstruction {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (W : DifferentialGradedModule.{0, 0, 0} (D₁.algebra.tensorProduct B₂))
    (Z : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (f : W ⟶ restrictScalars (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) Z)
    (H : Homotopy (pinBdryMap P₁ P₂ W) 0) :
    DifferentialGradedModule.shift
      (tensorCornerMod P₁.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) W) 1 ⟶
      tensorCornerMod P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅)
        (restrictScalars (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) Z) := by
  let f₄ := tensorCornerMap P₁.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) f
  let f₅ := tensorCornerMap P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) f
  let HZ := etaHomotopy hpf₁ hpf₂ P₁ P₂ Z
  refine
    { toFun :=
        { toFun := fun x ↦ f₅.toFun (H.toLinearMap x) - HZ.toLinearMap (f₄.toFun x)
          map_add' := fun x y ↦ by simp only [map_add]; abel
          map_smul' := fun r x ↦ by
            simp only [map_smul, RingHom.id_apply]
            have h1 : f₅.toFun (H.toLinearMap (r • x)) = r • f₅.toFun (H.toLinearMap x) := by
              have hr : H.toLinearMap (r • x) = r • H.toLinearMap x := by
                rw [← smul_one_smul B₁.Aᵐᵒᵖ r x, LinearMap.map_smul, smul_one_smul]
              rw [hr, f₅.toFun.map_smul]
            have h2 : HZ.toLinearMap (r • f₄.toFun x) = r • HZ.toLinearMap (f₄.toFun x) := by
              rw [← smul_one_smul B₁.Aᵐᵒᵖ r (f₄.toFun x), LinearMap.map_smul, smul_one_smul]
            rw [h1, h2, smul_sub] }
      map_smul := fun x a ↦ by
        let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
        have hH := H.toLinearMap.map_smul (op a) x
        have h4 := f₄.map_smul x a
        have h5 := fun y ↦ f₅.map_smul y a
        have hHZ := HZ.toLinearMap.map_smul (op a) (f₄.toFun x)
        letI := (tensorCornerMod P₁.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) W).rmodule
        letI := (tensorCornerMod P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) W).rmodule
        letI := (tensorCornerMod P₁.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) (restrictScalars φ Z)).rmodule
        letI := (tensorCornerMod P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) (restrictScalars φ Z)).rmodule
        change f₅.toFun (H.toLinearMap (op a • x)) - HZ.toLinearMap (f₄.toFun (op a • x)) =
          op a • (f₅.toFun (H.toLinearMap x) - HZ.toLinearMap (f₄.toFun x))
        rw [show H.toLinearMap (op a • x) = op a • H.toLinearMap x from hH,
          show f₅.toFun (op a • H.toLinearMap x) = op a • f₅.toFun (H.toLinearMap x) from h5 _,
          show f₄.toFun (op a • x) = op a • f₄.toFun x from h4,
          show HZ.toLinearMap (op a • f₄.toFun x) = op a • HZ.toLinearMap (f₄.toFun x) from hHZ,
          smul_sub]
      map_grading := fun p x hx ↦ by
        have h1 : H.toLinearMap x ∈ _ := H.map_grading (p + 1) x hx
        have h2 : HZ.toLinearMap (f₄.toFun x) ∈ _ := HZ.map_grading (p + 1) (f₄.toFun x) (f₄.map_grading (p + 1) x hx)
        rw [add_sub_cancel_right] at h1 h2
        exact Submodule.sub_mem _ (f₅.map_grading p _ h1) h2
      map_d := LinearMap.ext fun x ↦ by
        have hW := H.homotopy_eq x
        have hZ := HZ.homotopy_eq (f₄.toFun x)
        have hW' : (pinBdryMap P₁ P₂ W).toFun x =
            (tensorCornerMod P₁.forget _ _ _ _ W).d (H.toLinearMap x) +
              H.toLinearMap ((tensorCornerMod P₁.forget _ _ _ _ W).d x) := by
          simpa [sub_zero] using hW
        have hZ' : (pinBdryMap P₁ P₂ (restrictScalars _ Z)).toFun (f₄.toFun x) =
            (tensorCornerMod P₁.forget _ _ _ _ (restrictScalars _ Z)).d (HZ.toLinearMap (f₄.toFun x)) +
              HZ.toLinearMap ((tensorCornerMod P₁.forget _ _ _ _ (restrictScalars _ Z)).d (f₄.toFun x)) := by
          simpa [sub_zero] using hZ
        have hnat : f₅.toFun ((pinBdryMap P₁ P₂ W).toFun x) =
            (pinBdryMap P₁ P₂ (restrictScalars _ Z)).toFun (f₄.toFun x) := Subtype.ext (f.map_smul x.1 _)
        have hfd4 : f₄.toFun ((tensorCornerMod P₁.forget _ _ _ _ W).d x) =
            (tensorCornerMod P₁.forget _ _ _ _ (restrictScalars _ Z)).d (f₄.toFun x) :=
          LinearMap.congr_fun f₄.map_d x
        have hfd5 : f₅.toFun ((tensorCornerMod P₁.forget _ _ _ _ W).d (H.toLinearMap x)) =
            (tensorCornerMod P₁.forget _ _ _ _ (restrictScalars _ Z)).d (f₅.toFun (H.toLinearMap x)) :=
          LinearMap.congr_fun f₅.map_d (H.toLinearMap x)
        have hsum : (f₅.toFun (H.toLinearMap ((tensorCornerMod P₁.forget _ _ _ _ W).d x)) -
              HZ.toLinearMap (f₄.toFun ((tensorCornerMod P₁.forget _ _ _ _ W).d x))) +
            (tensorCornerMod P₁.forget _ _ _ _ (restrictScalars _ Z)).d
              (f₅.toFun (H.toLinearMap x) - HZ.toLinearMap (f₄.toFun x)) = 0 := by
          rw [map_sub, ← hfd5, hfd4]
          calc _ = f₅.toFun ((tensorCornerMod P₁.forget _ _ _ _ W).d (H.toLinearMap x) +
                      H.toLinearMap ((tensorCornerMod P₁.forget _ _ _ _ W).d x)) -
                    ((tensorCornerMod P₁.forget _ _ _ _ (restrictScalars _ Z)).d (HZ.toLinearMap (f₄.toFun x)) +
                      HZ.toLinearMap ((tensorCornerMod P₁.forget _ _ _ _ (restrictScalars _ Z)).d (f₄.toFun x))) := by
                rw [map_add]; abel
            _ = 0 := by rw [← hW', ← hZ', hnat, sub_self]
        change f₅.toFun (H.toLinearMap (((1 : ℤ).negOnePow : ℤ) • _)) -
            HZ.toLinearMap (f₄.toFun (((1 : ℤ).negOnePow : ℤ) • _)) = _
        rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, map_neg, map_neg,
          map_neg, map_neg]
        apply eq_of_sub_eq_zero
        calc -f₅.toFun (H.toLinearMap _) - -HZ.toLinearMap (f₄.toFun _) -
              (tensorCornerMod P₁.forget _ _ _ _ (restrictScalars _ Z)).d
                (f₅.toFun (H.toLinearMap x) - HZ.toLinearMap (f₄.toFun x))
            = -((f₅.toFun (H.toLinearMap _) - HZ.toLinearMap (f₄.toFun _)) +
                (tensorCornerMod P₁.forget _ _ _ _ (restrictScalars _ Z)).d
                  (f₅.toFun (H.toLinearMap x) - HZ.toLinearMap (f₄.toFun x))) := by abel
          _ = 0 := by rw [hsum, neg_zero] }

lemma toD'_map_tensorComp_eq_zero {A B : DifferentialGradedAlgebra.{0, 0} R}
    (P : Bimodule A B) (hP : TensorPreservesQuasiIso P)
    {M N : DifferentialGradedModule.{0, 0, 0} A} {g : M ⟶ N}
    (hg : (toD' A).map g = 0) :
    (toD' B).map ((tensorCompFunctor P).map g) = 0 := by
  have hnat1 := (derivedTensorIsoOfPreservesQuasiIso P hP).hom.naturality ((toHomotopyCategory A).map g)
  have hnat2 := congrArg (fun k ↦ (quasiIsomorphisms' B).Q.map k) ((tensorCompFunctor_quotient P).hom.naturality g)
  simp only [Functor.comp_map, Functor.map_comp] at hnat1 hnat2
  have h0 : (derivedTensorFunctor P).map ((toD' A).map g) = 0 := by rw [hg]; exact Functor.map_zero _ _ _
  have h0' : (derivedTensorFunctor P).map ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map g)) = 0 := h0
  rw [h0', Limits.zero_comp] at hnat1
  have h2 := (cancel_epi ((derivedTensorIsoOfPreservesQuasiIso P hP).hom.app ((toHomotopyCategory A).obj M))).mp
    (hnat1.symm.trans (Limits.comp_zero.symm))
  rw [h2, Limits.comp_zero] at hnat2
  exact (cancel_mono ((quasiIsomorphisms' B).Q.map ((tensorCompFunctor_quotient P).hom.app N))).mp
    (by rwa [Limits.zero_comp])

lemma isIso_of_isIso_rHom_regular {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M N : DifferentialGradedModule.{0, 0, 0} B} (f : (toD' B).obj M ⟶ (toD' B).obj N)
    (hf : IsIso ((rHomD (regular φ)).map f)) :
    IsIso f := by
  obtain ⟨P, p, hp_qi, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic B M
  haveI : IsIso ((toD' B).map p) := (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hp_qi
  obtain ⟨g, hg⟩ := exists_map_eq hP ((toD' B).map p ≫ f)
  have hB : kProj B (regular φ).rightModule := leftOrthogonal_acyclic_toHomotopyCategory_regularModule B
  have hnat := homDataDerivedIso_natural (regular φ) hB (regularHomData φ P) (regularHomData φ N)
    g (restrictMap φ g) (fun _ x _ b ↦ (g.map_smul x.1 b.1).symm)
  haveI : IsIso ((rHomD (regular φ)).map ((toD' B).map g)) := by
    rw [hg, Functor.map_comp]; infer_instance
  haveI : IsIso ((toD' A).map (restrictMap φ g)) := by
    have heq : (toD' A).map (restrictMap φ g) =
        (homDataDerivedIso (regular φ) hB P (regularHomData φ P)).hom ≫
          (rHomD (regular φ)).map ((toD' B).map g) ≫
          (homDataDerivedIso (regular φ) hB N (regularHomData φ N)).inv := by
      rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [heq]; infer_instance
  have hrg_qi : QuasiIso ((forgetToCochainComplex A).map (restrictMap φ g)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mp (show IsIso ((toD' A).map (restrictMap φ g)) from inferInstance)
  have hg_iso : IsIso ((toD' B).map g) := (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hrg_qi
  haveI : IsIso ((toD' B).map p ≫ f) := hg ▸ hg_iso
  exact IsIso.of_isIso_comp_left ((toD' B).map p) f

/-- General evaluation morphism `idemLeftBim ψ e ⊗_E (Z · e) ⟶ Z` sending `z ⊗ s ↦ z · s`. -/
def evalIdemLeft {S E : DifferentialGradedAlgebra.{0, 0} R} (ψ : E.Hom S)
    (e : S.A) (he : e ∈ S.grading 0) (hid : e * e = e) (hd : S.d e = 0)
    (hcomm : ∀ a : E.A, ψ.toAlgebraHom a * e = e * ψ.toAlgebraHom a)
    (Z : DifferentialGradedModule.{0, 0, 0} S) :
    tensorObj (idemLeftBim ψ e he hid hd hcomm) (idemRightMod Z ψ e he hid hd hcomm) ⟶ Z :=
  let T := idemLeftData e he hid hd
  let B := idemLeftBim ψ e he hid hd hcomm
  let M := idemRightMod Z ψ e he hid hd hcomm
  bimTensorLift B M Z
    { toLinearMap :=
        { toFun := fun z ↦
            let zv : Z.M := z.1
            { toFun := fun s ↦ Z.rmodule.smul (op (TwistCol.ent T s ())) zv
              map_add' := fun s₁ s₂ ↦ by
                letI := Z.rmodule
                change op (TwistCol.ent T (s₁ + s₂) ()) • zv = op (TwistCol.ent T s₁ ()) • zv + op (TwistCol.ent T s₂ ()) • zv
                rw [show TwistCol.ent T (s₁ + s₂) () = TwistCol.ent T s₁ () + TwistCol.ent T s₂ () from rfl,
                  MulOpposite.op_add, add_smul]
              map_smul' := fun r s ↦ by
                letI := Z.rmodule
                change op (TwistCol.ent T (r • s) ()) • zv = r • (op (TwistCol.ent T s ()) • zv)
                rw [show TwistCol.ent T (r • s) () = r • TwistCol.ent T s () from rfl,
                  MulOpposite.op_smul, smul_assoc] }
          map_add' := fun z₁ z₂ ↦ LinearMap.ext fun s ↦ Z.rmodule.smul_add _ z₁.1 z₂.1
          map_smul' := fun r z ↦ LinearMap.ext fun s ↦ rmod_smul_comm_R Z _ r z.1 }
      map_grading := fun p q z s ↦ by
        have hs : TwistCol.ent T s.1 () ∈ S.grading (q + 0) := s.2 ()
        rw [add_zero] at hs; exact Z.smul_mem p q z.1.1 _ z.2 hs
      map_d := fun p z s ↦ by
        letI := Z.rmodule; let zv : Z.M := z.1.1
        have hds : TwistCol.ent T ((TwistCol.module T).d s) () = S.d (TwistCol.ent T s ()) := by
          rw [TwistCol.ent_d]; simp only [T, idemLeftData, TwistCol.sgn, zero_mul, Int.negOnePow_zero,
            Units.val_one, one_zsmul, Finset.sum_const_zero, zero_add]
        change Z.d (op (TwistCol.ent T s ()) • zv) =
          op (TwistCol.ent T s ()) • Z.d zv + (p.negOnePow : ℤ) • (op (TwistCol.ent T ((TwistCol.module T).d s) ()) • zv)
        rw [hds]
        generalize TwistCol.ent T s () = u
        induction u using DirectSum.Decomposition.inductionOn S.grading with
        | zero => simp [map_zero, MulOpposite.op_zero]
        | add a b ha hb => simp only [MulOpposite.op_add, add_smul, map_add, smul_add, ha, hb]; abel
        | @homogeneous q u => exact Z.leibniz p q zv u.1 z.2 u.2
      balance := fun _ q m z s a ↦ by
        letI := Z.rmodule
        have hact := idemLeftBim_leftAct ψ e he hid hd hcomm a s
        change op (TwistCol.ent T s.1 ()) • (op (ψ.toAlgebraHom a.1) • z.1.1) =
          op (TwistCol.ent T ((B.leftAction.val.action m a).v q (q + m) rfl s).1 ()) • z.1.1
        rw [← mul_smul, ← op_mul, hact]
      map_right := fun z s b ↦ by
        letI := Z.rmodule
        let sv : (TwistCol.module T).M := s
        have hsm : TwistCol.ent T ((TwistCol.module T).rmodule.smul (op b) sv) () = TwistCol.ent T sv () * b :=
          TwistCol.ent_smul T b sv ()
        change op (TwistCol.ent T (B.rightModule.rmodule.smul (op b) s) ()) • z.1 =
          op b • (op (TwistCol.ent T s ()) • z.1)
        rw [show TwistCol.ent T (B.rightModule.rmodule.smul (op b) s) () = TwistCol.ent T s () * b from hsm,
          op_mul, mul_smul] }

/-- Evaluation morphism `cornerLeftBim ⊗_{B₁} (Z · (1 ⊗ e₅)) ⟶ Z` sending `z ⊗ s ↦ z · s`. -/
def evalCorner5 {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (Z : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)) :
    tensorObj (cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂)
      (tensorCornerMod P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅)
        (restrictScalars (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) Z)) ⟶ Z :=
  let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let ψ := shufInclL₀ B₁ D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁
  let e₅ := shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅
  let conv : tensorCornerMod P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅)
      (restrictScalars φ Z) ⟶
      idemRightMod Z ψ e₅ (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
        (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅) (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
        (fun a ↦ shufInclL_comm_idemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅ (P₁.forget.toAlgebraHom a)) :=
    { toFun :=
        { toFun := fun z ↦ ⟨z.1, by
            have h := shufInclA_tmul D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ 1 (P₂.idem P₂.v₅)
            rw [map_one, one_mul, P₂.forget_idem] at h
            have h1 := tensorInclLeft_mul_right D₁.algebra B₂ 1 (P₂.idem P₂.v₅)
            rw [map_one, one_mul] at h1
            have heq : φ.toAlgebraHom ((tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₅)) = e₅ :=
              (congrArg φ.toAlgebraHom h1).trans h
            exact (congrArg (fun t ↦ Z.rmodule.smul (op t) (z.1 : Z.M)) heq.symm).trans z.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun z a ↦ Subtype.ext (by
        have h := shufInclA_tmul D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ (P₁.forget.toAlgebraHom a) 1
        rw [map_one, map_one, mul_one] at h
        have h1 := tensorInclLeft_mul_right D₁.algebra B₂ (P₁.forget.toAlgebraHom a) 1
        rw [map_one, mul_one] at h1
        exact congrArg (fun t ↦ Z.rmodule.smul (op t) (z.1 : Z.M)) ((congrArg φ.toAlgebraHom h1).trans h))
      map_grading := fun _ _ hz ↦ hz
      map_d := rfl }
  (tensorCompFunctor (cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂)).map conv ≫
    evalIdemLeft ψ e₅ _ _ _ _ Z

lemma evalCorner5_pure {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (Z : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (z s) :
    (evalCorner5 hpf₁ hpf₂ P₁ P₂ Z).toFun
        ((tensorPure (cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂) _).toLinearMap z s) =
      Z.rmodule.smul (op (TwistCol.ent
        (idemLeftData (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
          (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
          (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
          (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)) s ())) z.1 :=
  (congrArg _ (tensorCompFunctor_map_pure (cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂) _ z s)).trans
    (bimTensorLift_pure _ _ _ _ _ s)

set_option maxHeartbeats 400000 in
/-- **Comparison criterion for `extendByPin`:** if `f : W ⟶ restrictScalars φ Z` is a strict
quasi-isomorphism and `pinObstruction ... W Z f H` vanishes in `D(B₁)`, then `extendByPin ... W H`
is isomorphic to `Z` in `D(S)`. -/
theorem extendByPin_iso_of_strict_qi {n₁ n₂ : ℕ} [Q₁ : Quiver.{0} (Fin n₁)] [Q₂ : Quiver.{0} (Fin n₂)]
    {B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {D₁ : QuiverDGData R (n := n₁)} {D₂ : QuiverDGData R (n := n₂)}
    {isPin₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → Bool} {isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool}
    (hpf₁ : ∀ {i j : Fin n₁} (e : Q₁.Hom i j), IsPinFree isPin₁ (D₁.boundary e))
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    {wt₁ : ∀ {i j : Fin n₁}, Q₁.Hom i j → ℕ} {wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ}
    (hw₁ : IsWeighted R wt₁ D₁) (hw₂ : IsWeighted R wt₂ D₂)
    (P₁ : PinFreeSub R B₁ D₁ isPin₁) (P₂ : SinglePinExt R B₂ D₂ isPin₂)
    (W : DifferentialGradedModule.{0, 0, 0} (D₁.algebra.tensorProduct B₂))
    (Y Z : DifferentialGradedModule.{0, 0, 0} (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂))
    (eY : restrictScalars (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) Y ≅ W)
    (f : W ⟶ restrictScalars (shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) Z)
    (hf_qi : IsIso ((toD' (D₁.algebra.tensorProduct B₂)).map f))
    (H : Homotopy (pinBdryMap P₁ P₂ W) 0)
    (hY_eta : ∀ y : Y.M, eY.hom.toFun (Y.rmodule.smul (op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)) y) =
      (H.toLinearMap (cut4Map P₁ P₂ W (koszulParity W (eY.hom.toFun y)))).1)
    (hobs : (toD' B₁).map (pinObstruction hpf₁ hpf₂ P₁ P₂ W Z f H) = 0) :
    Nonempty ((toD' (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).obj Y ≅
      (toD' (shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂)).obj Z) := by
  let S := shuffleDGA2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂
  let A := D₁.algebra.tensorProduct B₂
  let φ := shufInclA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂
  let f' : restrictScalars φ Y ⟶ restrictScalars φ Z := eY.hom ≫ f
  let fAdj : varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y ⟶ Z :=
    (tensorCompFunctor (regular φ)).map f' ≫ varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Z
  let NK := cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂
  let T₅ := idemLeftData (shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_mem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_idem D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
    (shufIdemR_d D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅)
  let Z₅ := tensorCornerMod P₁.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅)
    (restrictScalars φ Z)
  have hφ_e₅ : φ.toAlgebraHom ((tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₅)) =
      shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₅ := by
    have h := shufInclA_tmul D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ 1 (P₂.idem P₂.v₅)
    rw [map_one, one_mul, P₂.forget_idem] at h
    exact (congrArg φ.toAlgebraHom (by
      have h1 := tensorInclLeft_mul_right D₁.algebra B₂ 1 (P₂.idem P₂.v₅)
      rw [map_one, one_mul] at h1; exact h1)).trans h
  have hφ_e₄ : φ.toAlgebraHom ((tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₄)) =
      shufIdemR D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂.v₄ := by
    have h := shufInclA_tmul D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ 1 (P₂.idem P₂.v₄)
    rw [map_one, one_mul, P₂.forget_idem] at h
    exact (congrArg φ.toAlgebraHom (by
      have h1 := tensorInclLeft_mul_right D₁.algebra B₂ 1 (P₂.idem P₂.v₄)
      rw [map_one, one_mul] at h1; exact h1)).trans h
  let eval₅ := evalCorner5 hpf₁ hpf₂ P₁ P₂ Z
  let c₄ : cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ Y ⟶
      tensorCornerMod P₁.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) W :=
    { toFun :=
        { toFun := fun x ↦ ⟨eY.hom.toFun (cornerRightVal B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ x), by
            have hx : Y.rmodule.smul (op (φ.toAlgebraHom ((tensorInclRight D₁.algebra B₂).toAlgebraHom (P₂.idem P₂.v₄))))
                (cornerRightVal B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ x) =
                cornerRightVal B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ x := hφ_e₄.symm ▸ x.2
            exact (eY.hom.map_smul _ _).symm.trans (congrArg eY.hom.toFun hx)⟩
          map_add' := fun x y ↦ Subtype.ext (eY.hom.toFun.map_add _ _)
          map_smul' := fun r x ↦ Subtype.ext (eY.hom.toFun.map_smul r _) }
      map_smul := fun x a ↦ Subtype.ext (by
        have hL := shufInclA_tmul D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ (P₁.forget.toAlgebraHom a) 1
        rw [map_one, map_one, mul_one] at hL
        have h1 := tensorInclLeft_mul_right D₁.algebra B₂ (P₁.forget.toAlgebraHom a) 1
        rw [map_one, mul_one] at h1
        have heq := (congrArg φ.toAlgebraHom h1).trans hL
        have hm := eY.hom.map_smul (cornerRightVal B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ x)
          ((tensorInclLeft D₁.algebra B₂).toAlgebraHom (P₁.forget.toAlgebraHom a))
        change eY.hom.toFun (Y.rmodule.smul (op ((shuffleInclL2 D₁ D₂ isPin₁ isPin₂ hpf₁ hpf₂).toAlgebraHom (P₁.forget.toAlgebraHom a))) _) = _
        rw [← heq]; exact hm)
      map_grading := fun p x hx ↦ eY.hom.map_grading p _ hx
      map_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun eY.hom.map_d _) }
  have hcomp_eq : varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ Y ≫ fAdj =
      (tensorCompFunctor NK).map (shiftMap c₄ 1 ≫ pinObstruction hpf₁ hpf₂ P₁ P₂ W Z f H) ≫ eval₅ := by
    refine bimTensor_hom_ext fun x s ↦ ?_
    induction x using DirectSum.Decomposition.inductionOn
        (DifferentialGradedModule.shift (cornerRightMod₀ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ Y) 1).grading with
    | zero => simp [map_zero, LinearMap.zero_apply]
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | @homogeneous p x =>
      let g₅ := shiftMap c₄ 1 ≫ pinObstruction hpf₁ hpf₂ P₁ P₂ W Z f H
      change fAdj.toFun ((varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ Y).toFun
          ((tensorPure NK _).toLinearMap x.1 s)) =
        eval₅.toFun (((tensorCompFunctor NK).map g₅).toFun ((tensorPure NK _).toLinearMap x.1 s))
      rw [varAlpha_pure_homog D₂ isPin₂ hpf₂ D₁ isPin₁ hpf₁ P₁ P₂ Y x s, map_zsmul, map_sub]
      rw [congrArg eval₅.toFun (tensorCompFunctor_map_pure NK g₅ x.1 s)]
      have hfAdj_pure : ∀ (w : Y.M) (t : S.A),
          fAdj.toFun ((tensorPure (regular φ) (restrictScalars φ Y)).toLinearMap w t) =
            Z.rmodule.smul (op t) (f.toFun (eY.hom.toFun w)) := fun w t ↦ by
        change (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Z).toFun
          (((tensorCompFunctor (regular φ)).map f').toFun
            ((tensorPure (regular φ) (restrictScalars φ Y)).toLinearMap w t)) = _
        rw [tensorCompFunctor_map_pure, varMu_pure]; rfl
      rw [hfAdj_pure, hfAdj_pure, evalCorner5_pure]
      let yv : Y.M := @cornerRightVal R _ n₁ n₂ Q₁ Q₂ B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ Y x.1
      let xv : W.M := eY.hom.toFun yv
      have hxv_mem : xv ∈ W.grading (p + 1) := eY.hom.map_grading (p + 1) yv x.2
      have hηY : eY.hom.toFun (Y.rmodule.smul (op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)) yv) =
          ((p + 1).negOnePow : ℤ) • (H.toLinearMap (c₄.toFun x.1)).1 := by
        rw [hY_eta yv, show eY.hom.toFun yv = xv from rfl, koszulParity_of_mem W hxv_mem, map_zsmul, map_zsmul]
        exact congrArg (fun u ↦ ((p + 1).negOnePow : ℤ) • (H.toLinearMap u).1) (Subtype.ext (c₄.toFun x.1).2)
      letI := Z.rmodule
      let fz : W.M → Z.M := fun w ↦ f.toFun w
      let ez : Z.M := ((etaHomotopy hpf₁ hpf₂ P₁ P₂ Z).toLinearMap
        ((tensorCornerMap P₁.forget _ _ _ _ f).toFun (c₄.toFun x.1))).1
      have hηZ : op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) • fz xv =
          ((p + 1).negOnePow : ℤ) • ez := by
        change op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) • fz xv =
          ((p + 1).negOnePow : ℤ) • (op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) • koszulParity Z (fz xv))
        rw [koszulParity_of_mem Z (f.map_grading (p + 1) xv hxv_mem),
          show op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) • (((p + 1).negOnePow : ℤ) • fz xv) =
              ((p + 1).negOnePow : ℤ) • (op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂) • fz xv) from
            zsmul_comm_rmod Z _ _ _, smul_smul, sgn_sq_es, one_zsmul]
      change ((p + 1).negOnePow : ℤ) • (op (TwistCol.ent T₅ s ()) • fz (eY.hom.toFun (Y.rmodule.smul (op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂)) yv)) -
          op (shufEta D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ * TwistCol.ent T₅ s ()) • fz xv) =
        op (TwistCol.ent T₅ s ()) • (fz (H.toLinearMap (c₄.toFun x.1)).1 - ez)
      rw [hηY, show fz (((p + 1).negOnePow : ℤ) • (H.toLinearMap (c₄.toFun x.1)).1) =
          ((p + 1).negOnePow : ℤ) • fz (H.toLinearMap (c₄.toFun x.1)).1 from map_zsmul f.toFun _ _,
        op_mul, mul_smul, hηZ,
        show op (TwistCol.ent T₅ s ()) • (((p + 1).negOnePow : ℤ) • fz (H.toLinearMap (c₄.toFun x.1)).1) =
            ((p + 1).negOnePow : ℤ) • (op (TwistCol.ent T₅ s ()) • fz (H.toLinearMap (c₄.toFun x.1)).1) from
          zsmul_comm_rmod Z _ _ _,
        show op (TwistCol.ent T₅ s ()) • (((p + 1).negOnePow : ℤ) • ez) =
            ((p + 1).negOnePow : ℤ) • (op (TwistCol.ent T₅ s ()) • ez) from zsmul_comm_rmod Z _ _ _,
        ← smul_sub, smul_smul, sgn_sq_es, one_zsmul, smul_sub]
  have h0 : (toD' S).map (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ Y) ≫ (toD' S).map fAdj = 0 := by
    rw [← (toD' S).map_comp, hcomp_eq, (toD' S).map_comp]
    have htpNK : TensorPreservesQuasiIso NK :=
      tensorPreservesQuasiIso_cornerLeftBim B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hw₁ hw₂ P₁ P₂
    rw [toD'_map_tensorComp_eq_zero NK htpNK (by rw [(toD' B₁).map_comp, hobs, Limits.comp_zero]),
      Limits.zero_comp]
  have hses := varSES_exact B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ hw₁ hw₂ P₁ P₂ Y
  have hdist := shortExactDelta_mem_distTriang
    (varAlpha B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ Y)
    (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y)
    (varAlpha_comp_varMu B₁ D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₁ P₂ Y)
    hses.1 hses.2.1 hses.2.2
  obtain ⟨t, ht⟩ := Triangle.yoneda_exact₂ _ hdist ((toD' S).map fAdj) h0
  haveI : IsIso t := by
    refine isIso_of_isIso_rHom_regular φ t ?_
    have hu : regularStrictUnit φ (restrictScalars φ Y) ≫
        restrictMap φ (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y) = 𝟙 (restrictScalars φ Y) := by
      refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ ?_)
      change (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y).toFun
        ((tensorPure (regular φ) (restrictScalars φ Y)).toLinearMap y (1 : S.A)) = y
      exact (varMu_pure D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y y 1).trans (by
        rw [op_one]; exact Y.rmodule.one_smul y)
    have huf : regularStrictUnit φ (restrictScalars φ Y) ≫ restrictMap φ fAdj = f' := by
      refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ ?_)
      change (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Z).toFun
        (((tensorCompFunctor (regular φ)).map f').toFun
          ((tensorPure (regular φ) (restrictScalars φ Y)).toLinearMap y (1 : S.A))) = f'.toFun y
      exact (congrArg (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Z).toFun
          (tensorCompFunctor_map_pure (regular φ) f' y (1 : S.A))).trans
        ((varMu_pure D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Z (f'.toFun y) 1).trans (by
          rw [op_one]; exact Z.rmodule.one_smul _))
    have hS : kProj S (regular φ).rightModule := leftOrthogonal_acyclic_toHomotopyCategory_regularModule S
    let eAY := homDataDerivedIso (regular φ) hS _ (regularHomData φ (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y))
    let eRY := homDataDerivedIso (regular φ) hS Y (regularHomData φ Y)
    let eRZ := homDataDerivedIso (regular φ) hS Z (regularHomData φ Z)
    have hnatμ := homDataDerivedIso_natural (regular φ) hS
      (regularHomData φ (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y)) (regularHomData φ Y)
      (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y)
      (restrictMap φ (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y)) (fun _ x _ b ↦
        ((varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y).map_smul x.1 b.1).symm)
    have hnatf := homDataDerivedIso_natural (regular φ) hS
      (regularHomData φ (varA D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y)) (regularHomData φ Z)
      fAdj (restrictMap φ fAdj) (fun _ x _ b ↦ (fAdj.map_smul x.1 b.1).symm)
    have heq : (toD' A).map f' ≫ eRZ.hom =
        eRY.hom ≫ (rHomD (regular φ)).map t := by
      have ht' : (rHomD (regular φ)).map ((toD' S).map fAdj) =
          (rHomD (regular φ)).map ((toD' S).map (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y)) ≫
            (rHomD (regular φ)).map t :=
        (congrArg (rHomD (regular φ)).map (show (toD' S).map fAdj =
            (toD' S).map (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y) ≫ t from ht)).trans (Functor.map_comp _ _ _)
      have hnatf' : (toD' A).map (restrictMap φ fAdj) ≫ eRZ.hom =
          eAY.hom ≫ (rHomD (regular φ)).map ((toD' S).map fAdj) := hnatf
      have hnatμ' : (toD' A).map (restrictMap φ (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y)) ≫ eRY.hom =
          eAY.hom ≫ (rHomD (regular φ)).map ((toD' S).map (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y)) := hnatμ
      calc (toD' A).map f' ≫ eRZ.hom
          = (toD' A).map (regularStrictUnit φ (restrictScalars φ Y)) ≫
              ((toD' A).map (restrictMap φ fAdj) ≫ eRZ.hom) := by
            rw [← Category.assoc, ← (toD' A).map_comp, huf]
        _ = (toD' A).map (regularStrictUnit φ (restrictScalars φ Y)) ≫
              eAY.hom ≫ (rHomD (regular φ)).map ((toD' S).map (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y)) ≫
              (rHomD (regular φ)).map t := by
            congr 1; exact hnatf'.trans (congrArg (eAY.hom ≫ ·) ht')
        _ = ((toD' A).map (regularStrictUnit φ (restrictScalars φ Y)) ≫
              (toD' A).map (restrictMap φ (varMu D₁ B₂ D₂ isPin₁ isPin₂ hpf₁ hpf₂ P₂ Y))) ≫
              eRY.hom ≫ (rHomD (regular φ)).map t := by
            rw [Category.assoc]; congr 1
            rw [← Category.assoc, ← Category.assoc]; exact congrArg (· ≫ (rHomD (regular φ)).map t) hnatμ'.symm
        _ = eRY.hom ≫ (rHomD (regular φ)).map t := by
            rw [← (toD' A).map_comp, hu, (toD' A).map_id, Category.id_comp]
    haveI : IsIso ((toD' A).map f') := by
      change IsIso ((toD' A).map (eY.hom ≫ f)); rw [(toD' A).map_comp]; infer_instance
    haveI : IsIso (eRY.hom ≫ (rHomD (regular φ)).map t) := by rw [← heq]; infer_instance
    exact IsIso.of_isIso_comp_left eRY.hom ((rHomD (regular φ)).map t)
  exact ⟨asIso t⟩

end ExtendByPin

/-! ## Section 3: Homotopical projectivity helpers -/

section KProjHelpers

variable {R : Type} [CommRing R]

lemma kProj_retract {A : DifferentialGradedAlgebra.{0, 0} R}
    {M P : DifferentialGradedModule.{0, 0, 0} A} (hP : kProj A P)
    (i : M ⟶ P) (r : P ⟶ M) (hir : i ≫ r = 𝟙 M) : kProj A M := by
  intro N f hN
  have hrf : (toHomotopyCategory A).map r ≫ f = 0 := hP ((toHomotopyCategory A).map r ≫ f) hN
  have h1 := congrArg ((toHomotopyCategory A).map i ≫ ·) hrf
  rw [← Category.assoc, ← (toHomotopyCategory A).map_comp, hir, (toHomotopyCategory A).map_id,
    Category.id_comp, Limits.comp_zero] at h1
  exact h1

lemma kProj_idemRight {A B : DifferentialGradedAlgebra.{0, 0} R}
    (φ : B.Hom A) (e : A.A) (he : e ∈ A.grading 0) (hid : e * e = e) (hd : A.d e = 0)
    (hcomm : ∀ b : B.A, φ.toAlgebraHom b * e = e * φ.toAlgebraHom b)
    (M : DifferentialGradedModule.{0, 0, 0} A) (hM : kProj B (restrictScalars φ M)) :
    kProj B (idemRightMod M φ e he hid hd hcomm) := by
  let incl : idemRightMod M φ e he hid hd hcomm ⟶ restrictScalars φ M :=
    { toFun := Submodule.subtype _
      map_smul := fun _ _ ↦ rfl
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  let retr : restrictScalars φ M ⟶ idemRightMod M φ e he hid hd hcomm :=
    { toFun :=
        { toFun := fun m ↦ ⟨M.rmodule.smul (op e) m, by
            letI := M.rmodule; let mv : M.M := m
            change op e • (op e • mv) = op e • mv
            rw [← mul_smul, ← op_mul, hid]⟩
          map_add' := fun x y ↦ Subtype.ext (M.rmodule.smul_add (op e) (x : M.M) (y : M.M))
          map_smul' := fun r x ↦ Subtype.ext (rmod_smul_comm_R M e r (x : M.M)) }
      map_smul := fun m b ↦ Subtype.ext (by
        letI := M.rmodule; let mv : M.M := m
        change op e • (op (φ.toAlgebraHom b) • mv) = op (φ.toAlgebraHom b) • (op e • mv)
        rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul, hcomm b])
      map_grading := fun p m hm ↦ by
        have h := M.smul_mem p 0 (m : M.M) e hm he; rwa [add_zero] at h
      map_d := LinearMap.ext fun m ↦ Subtype.ext (by
        letI := M.rmodule; let mv : M.M := m
        change op e • M.d mv = M.d (op e • mv)
        induction mv using DirectSum.Decomposition.inductionOn M.grading with
        | zero => simp [map_zero]
        | add a b ha hb => simp only [map_add, smul_add, ha, hb]
        | @homogeneous p u =>
          rw [M.leibniz p 0 u.1 e u.2 he, hd, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]) }
  refine kProj_retract hM incl retr (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext x.2))

lemma kProj_shift {A : DifferentialGradedAlgebra.{0, 0} R}
    {P : DifferentialGradedModule.{0, 0, 0} A} (hP : kProj A P) (k : ℤ) :
    kProj A (DifferentialGradedModule.shift P k) := by
  intro N f hN
  obtain ⟨g, rfl⟩ := (toHomotopyCategory A).map_surjective f
  let g' : P ⟶ DifferentialGradedModule.shift N.as (-k) :=
    { toFun := g.toFun
      map_smul := g.map_smul
      map_grading := fun p x hx ↦ by
        have h := g.map_grading (p - k) x (P.mem_grading_congr (by ring) hx)
        exact N.as.mem_grading_congr (by ring) h
      map_d := LinearMap.ext fun x ↦ by
        have hd := LinearMap.congr_fun g.map_d x
        change g.toFun (P.d x) = ((-k).negOnePow : ℤ) • N.as.d (g.toFun x)
        have hd' : g.toFun ((k.negOnePow : ℤ) • P.d x) = N.as.d (g.toFun x) := hd
        rw [map_zsmul] at hd'
        rw [← hd', smul_smul, ← sgn_add_es, neg_add_cancel, Int.negOnePow_zero, Units.val_one, one_zsmul] }
  have hN' : acyclic' A ((toHomotopyCategory A).obj (DifferentialGradedModule.shift N.as (-k))) :=
    acyclic_shift hN (-k)
  have h0 : (toHomotopyCategory A).map g' = 0 := hP ((toHomotopyCategory A).map g') hN'
  obtain ⟨H⟩ := (Quotient.functor_map_eq_iff (homotopyRel A) g' 0).mp h0
  exact (Quotient.functor_map_eq_iff (homotopyRel A) g 0).mpr
    ⟨{ toLinearMap :=
         { toFun := fun x ↦ (k.negOnePow : ℤ) • H.toLinearMap x
           map_add' := fun x y ↦ by rw [map_add, smul_add]
           map_smul' := fun a x ↦ by
             change (k.negOnePow : ℤ) • H.toLinearMap (a • x) = a • ((k.negOnePow : ℤ) • H.toLinearMap x)
             rw [H.toLinearMap.map_smul, smul_comm] }
       map_grading := fun p x hx ↦ by
         have h := H.map_grading (p + k) x hx
         exact zsmul_mem (N.as.mem_grading_congr (by ring) h) _
       homotopy_eq := fun x ↦ by
         let hval : P.M → N.as.M := fun u ↦ H.toLinearMap u
         have h : (g.toFun x : N.as.M) - (0 : N.as.M) =
             ((-k).negOnePow : ℤ) • N.as.d (hval x) + hval (P.d x) := H.homotopy_eq x
         have h1 : hval ((k.negOnePow : ℤ) • P.d x) = (k.negOnePow : ℤ) • hval (P.d x) := by
           rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R,
             ← smul_one_smul A.Aᵐᵒᵖ ((k.negOnePow : ℤ) : R) (P.d x)]
           exact (H.toLinearMap.map_smul _ _).trans (smul_one_smul A.Aᵐᵒᵖ _ _)
         change (g.toFun x : N.as.M) - (0 : N.as.M) =
           N.as.d ((k.negOnePow : ℤ) • hval x) + (k.negOnePow : ℤ) • hval ((k.negOnePow : ℤ) • P.d x)
         rw [map_zsmul, h1, smul_smul, sgn_sq_es, one_zsmul]
         rw [Int.negOnePow_neg] at h; exact h }⟩

section EmptyQuiver

local instance (priority := 10000) emptyFinQuiver (n : ℕ) : Quiver.{0} (Fin n) :=
  oldQuiver (fun _ _ ↦ PEmpty)

/-- Empty-arrow quiver DG data on `Fin n`. -/
def emptyQuiverDGData (n : ℕ) : @QuiverDGData R _ n (oldQuiver (fun _ _ ↦ PEmpty)) where
  degree := fun e ↦ PEmpty.elim e
  boundary := fun e ↦ PEmpty.elim e
  boundary_degree := fun e ↦ PEmpty.elim e
  boundary_left := fun e ↦ PEmpty.elim e
  boundary_right := fun e ↦ PEmpty.elim e
  boundary_closed := fun e ↦ PEmpty.elim e

/-- The empty-arrow quiver DG algebra is homotopically projective over `R` (any `CommRing R`). -/
lemma kProj_ground_emptyQuiver (n : ℕ) :
    kProj (groundDGA R) (restrictScalars (baseHom (@oldAlg R _ n (fun _ _ ↦ PEmpty) (emptyQuiverDGData (R := R) n)))
      (regularModule (@oldAlg R _ n (fun _ _ ↦ PEmpty) (emptyQuiverDGData (R := R) n)))) := by
  let D₀ := emptyQuiverDGData (R := R) n
  let A₀ := @oldAlg R _ n (fun _ _ ↦ PEmpty) D₀
  intro N f hN
  obtain ⟨g, rfl⟩ := (toHomotopyCategory (groundDGA R)).map_surjective f
  have hNac : N.as.toCochainComplex.Acyclic := hN
  let onPath : TauCeti.Quiver.TotalPath (Fin n) → N.as.M := fun p ↦
    match p with
    | ⟨i, _, Quiver.Path.nil⟩ => bound N.as 0 (g.toFun (vertexIdempotent R i))
    | ⟨_, _, Quiver.Path.cons _ e⟩ => PEmpty.elim e
  let hR : pathAlgebra R (Fin n) →ₗ[R] N.as.M :=
    (Finsupp.lsum R fun p ↦ LinearMap.toSpanSingleton R N.as.M (onPath p)).comp
      (pathAlgebraBasis R (Fin n)).repr.toLinearMap
  have hR_nil : ∀ i : Fin n, hR (ofPath ⟨i, i, Quiver.Path.nil⟩) =
      bound N.as 0 (g.toFun (vertexIdempotent R i)) := fun i ↦ by
    dsimp only [hR, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hb : ofPath ⟨i, i, Quiver.Path.nil⟩ = pathAlgebraBasis R (Fin n) ⟨i, i, Quiver.Path.nil⟩ :=
      (congrFun (coe_pathAlgebraBasis R (Fin n)) _).symm
    rw [hb]; simp only [LinearEquiv.coe_toLinearMap, Module.Basis.repr_self, Finsupp.lsum_single,
      LinearMap.toSpanSingleton_apply, one_smul, onPath]
  have hbound_d : ∀ i : Fin n, N.as.d (bound N.as 0 (g.toFun (vertexIdempotent R i))) =
      g.toFun (vertexIdempotent R i) := fun i ↦ by
    have hmem : g.toFun (vertexIdempotent R i) ∈ N.as.grading 0 :=
      g.map_grading 0 _ (vertexIdempotent_mem_gradeBy_zero D₀.degree i)
    have hdz : N.as.d (g.toFun (vertexIdempotent R i)) = 0 := by
      have hd := LinearMap.congr_fun g.map_d (vertexIdempotent R i)
      exact hd.symm.trans (by
        change g.toFun (A₀.d (vertexIdempotent R i)) = 0
        rw [show A₀.d (vertexIdempotent R i) = 0 from liftDerivation_vertexIdempotent R D₀.degree D₀.boundary i,
          map_zero])
    by_cases h0 : g.toFun (vertexIdempotent R i) = 0
    · rw [h0, bound_zero, map_zero]
    · unfold bound
      obtain ⟨z, hz, hdz'⟩ := exists_d_eq_of_isZero_homology N.as 0 ((hNac 0).isZero_homology) _ hmem hdz
      split_ifs with h
      · exact h.2.choose_spec.2
      · exact absurd ⟨h0, z, hz, hdz'⟩ h
  exact (Quotient.functor_map_eq_iff (homotopyRel (groundDGA R)) g 0).mpr
    ⟨{ toLinearMap :=
         { toFun := hR
           map_add' := map_add hR
           map_smul' := fun a x ↦ by
             let r : R := a.unop
             have ha : a = op (algebraMap R (groundDGA R).A r) := rfl
             rw [ha, op_algebraMap_smul, map_smul, RingHom.id_apply, op_algebraMap_smul] }
       map_grading := fun m y hy ↦ by
         change y ∈ gradeBy R D₀.degree m at hy
         rw [gradeBy_eq_span_image_basis] at hy
         refine Submodule.span_induction (p := fun u _ ↦ hR u ∈ N.as.grading (m - 1)) ?_
           (by rw [map_zero]; exact Submodule.zero_mem _)
           (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
           (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hy
         rintro _ ⟨⟨i, j, q⟩, hp, rfl⟩
         cases q with
         | nil =>
           have hm0 : (0 : ℤ) = m := by simpa [Quiver.Path.addWeight_nil] using hp
           rw [← hm0, coe_pathAlgebraBasis, hR_nil]
           exact bound_mem N.as 0 _
         | cons _ e => exact e.elim
       homotopy_eq := fun y ↦ by
         change g.toFun y - 0 = N.as.d (hR y) + hR (A₀.d y)
         rw [sub_zero]
         induction y using induction_linear with
         | zero => simp [map_zero]
         | add u v hu hv => simp only [map_add, hu, hv]; abel
         | single p c =>
           rcases p with ⟨i, j, q⟩
           cases q with
           | nil =>
             rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, map_smul, map_smul, hR_nil,
               ← vertexIdempotent_eq_ofPath (k := R) i,
               show A₀.d (vertexIdempotent R i) = 0 from liftDerivation_vertexIdempotent R D₀.degree D₀.boundary i,
               map_zero, smul_zero, add_zero, hbound_d i]
           | cons _ e => exact e.elim }⟩

/-- DG algebra map from the empty-arrow quiver DGA determined by orthogonal closed degree-`0` idempotents. -/
def emptyQuiverHom (n : ℕ) (E : DifferentialGradedAlgebra.{0, 0} R)
    (e : Fin n → E.A) (he_mem : ∀ i, e i ∈ E.grading 0) (he_d : ∀ i, E.d (e i) = 0)
    (he_idem : ∀ i, e i * e i = e i) (he_ne : ∀ i j, i ≠ j → e i * e j = 0)
    (he_sum : ∑ i : Fin n, e i = 1) :
    (@oldAlg R _ n (fun _ _ ↦ PEmpty) (emptyQuiverDGData (R := R) n)).Hom E :=
  let D₀ := emptyQuiverDGData (R := R) n
  let onPath : TauCeti.Quiver.TotalPath (Fin n) → E.A := fun p ↦
    match p with
    | ⟨i, _, Quiver.Path.nil⟩ => e i
    | ⟨_, _, Quiver.Path.cons _ a⟩ => PEmpty.elim a
  letI : Ring E.A := E.ring
  letI : Algebra R E.A := E.isAlg
  let alg : pathAlgebra R (Fin n) →ₐ[R] E.A :=
    pathLift R (B := E.A) onPath
      (fun {a b c} p q ↦ by
        cases p with
        | nil => cases q with | nil => exact he_idem _ | cons _ u => exact u.elim
        | cons _ u => exact u.elim)
      (fun {x y} hxy ↦ by
        rcases x with ⟨_, _, p⟩; rcases y with ⟨_, _, q⟩
        cases p with
        | nil => cases q with | nil => exact he_ne _ _ (Ne.symm hxy) | cons _ u => exact u.elim
        | cons _ u => exact u.elim)
      (by
        have hfin : Fintype.ofFinite (Fin n) = Fin.fintype n := Subsingleton.elim _ _
        rw [hfin]; exact he_sum)
  { toAlgebraHom := alg
    map_grading := fun m y hy ↦ by
      change y ∈ gradeBy R D₀.degree m at hy
      rw [gradeBy_eq_span_image_basis] at hy
      refine Submodule.span_induction (p := fun u _ ↦ alg u ∈ E.grading m) ?_
        (by rw [map_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
        (fun r _ _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h₁) hy
      rintro _ ⟨⟨i, j, q⟩, hp, rfl⟩
      cases q with
      | nil =>
        have hm0 : (0 : ℤ) = m := by simpa [Quiver.Path.addWeight_nil] using hp
        rw [← hm0, coe_pathAlgebraBasis, pathLift_ofPath]
        exact he_mem i
      | cons _ u => exact u.elim
    map_d := fun y ↦ by
      induction y using induction_linear with
      | zero => rw [map_zero, map_zero, map_zero]
      | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
      | single p c =>
        rcases p with ⟨i, j, q⟩
        cases q with
        | nil =>
          rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, map_smul]; congr 1
          have halg_nil : alg (ofPath ⟨i, i, Quiver.Path.nil⟩) = e i := pathLift_ofPath R onPath _ _ _ _
          have hd_nil : (@oldAlg R _ n (fun _ _ ↦ PEmpty) D₀).d (ofPath ⟨i, i, Quiver.Path.nil⟩) = 0 := by
            rw [← vertexIdempotent_eq_ofPath (k := R) i]
            exact liftDerivation_vertexIdempotent R D₀.degree D₀.boundary i
          rw [hd_nil, map_zero]
          exact (congrArg E.d halg_nil).trans (he_d i) |>.symm
        | cons _ u => exact u.elim }

lemma emptyQuiverHom_ofPath_nil (n : ℕ) (E : DifferentialGradedAlgebra.{0, 0} R)
    (e : Fin n → E.A) (he_mem he_d he_idem he_ne he_sum) (i : Fin n) :
    (emptyQuiverHom n E e he_mem he_d he_idem he_ne he_sum).toAlgebraHom
      (oldPath (emptyQuiverDGData (R := R) n) (Quiver.Path.nil (a := i))) = e i := by
  letI : Ring E.A := E.ring; letI : Algebra R E.A := E.isAlg
  dsimp only [emptyQuiverHom, oldPath]
  exact pathLift_ofPath R _ _ _ _ _

end EmptyQuiver

/-- A weighted quiver DG algebra is homotopically projective over the ground ring `R`. -/
lemma kProj_ground_of_isWeighted {n : ℕ} [Q : Quiver.{0} (Fin n)]
    {wt : ∀ {i j : Fin n}, Q.Hom i j → ℕ} {D : QuiverDGData R (n := n)}
    (hw : IsWeighted R wt D) :
    kProj (groundDGA R) (restrictScalars (baseHom D.algebra) (regularModule D.algebra)) := by
  let H₀ : Fin n → Fin n → Type := fun _ _ ↦ PEmpty
  let D₀ := emptyQuiverDGData (R := R) n
  let cls : ∀ {i j : Fin n}, Q.Hom i j ≃ (H₀ i j ⊕ Q.Hom i j) := fun {i j} ↦
    { toFun := Sum.inr
      invFun := fun s ↦ s.elim PEmpty.elim id
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦ by cases s with | inl e => exact e.elim | inr e => rfl }
  let φ := emptyQuiverHom n D.algebra
    (fun i ↦ vertexIdempotent R i)
    (fun i ↦ vertexIdempotent_mem_gradeBy_zero D.degree i)
    (fun i ↦ liftDerivation_vertexIdempotent R D.degree D.boundary i)
    (fun i ↦ by
      have h := vertexIdempotent_eq_ofPath (k := R) i
      rw [h]; exact ofPath_mul_ofPath_of_comp Quiver.Path.nil Quiver.Path.nil)
    (fun i j hij ↦ vertexIdempotent_mul_vertexIdempotent_of_ne hij)
    (one_def (k := R)).symm
  have h1 : kProj (oldAlg D₀) (restrictScalars φ (regularModule D.algebra)) :=
    @leftOrthogonal_restrictScalars_of_isWeighted R _ n Q H₀ (fun i j ↦ Q.Hom i j) cls wt D D₀ φ
      (fun {a b} q ↦ by
        cases q with
        | nil =>
          exact (emptyQuiverHom_ofPath_nil n D.algebra _ _ _ _ _ _ a).trans
            (vertexIdempotent_eq_ofPath (k := R) a)
        | cons _ e => exact e.elim)
      (fun e ↦ e.elim) hw
  have h0 := kProj_ground_emptyQuiver (R := R) n
  have hbase : ∀ r : R, (φ.toAlgebraHom ((baseHom (@oldAlg R _ n H₀ D₀)).toAlgebraHom r)) =
      (baseHom D.algebra).toAlgebraHom r := fun r ↦ by
    change φ.toAlgebraHom (algebraMap R _ r) = algebraMap R D.algebra.A r
    exact AlgHom.commutes φ.toAlgebraHom r
  let eIso : restrictScalars (baseHom (@oldAlg R _ n H₀ D₀)) (restrictScalars φ (regularModule D.algebra)) ≅
      restrictScalars (baseHom D.algebra) (regularModule D.algebra) :=
    { hom := { toFun := LinearMap.id
               map_smul := fun (x : D.algebra.A) r ↦ congrArg (x * ·) (hbase r)
               map_grading := fun _ _ hx ↦ hx, map_d := rfl }
      inv := { toFun := LinearMap.id
               map_smul := fun (x : D.algebra.A) r ↦ (congrArg (x * ·) (hbase r)).symm
               map_grading := fun _ _ hx ↦ hx, map_d := rfl }
      hom_inv_id := rfl, inv_hom_id := rfl }
  exact (acyclic' (groundDGA R)).leftOrthogonal.prop_of_iso
    ((toHomotopyCategory (groundDGA R)).mapIso eIso)
    (kProj_restrict (baseHom (@oldAlg R _ n H₀ D₀)) h0 h1)

/-- Restriction from `A ⊗ D₂₀` to `A` preserves homotopical projectivity when `D₂₀` is weighted. -/
lemma kProj_tensor_left_of_isWeighted {A : DifferentialGradedAlgebra.{0, 0} R}
    {n₂ : ℕ} [Q₂ : Quiver.{0} (Fin n₂)] {wt₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → ℕ}
    {D₂ : QuiverDGData R (n := n₂)} (hw₂ : IsWeighted R wt₂ D₂) :
    kProj A (restrictScalars (tensorInclLeft A D₂.algebra) (regularModule (A.tensorProduct D₂.algebra))) := by
  let C := restrictScalars (baseHom D₂.algebra) (regularModule D₂.algebra)
  have hC : kProj (groundDGA R) C := kProj_ground_of_isWeighted hw₂
  have hA : kProj A (regularModule A) := leftOrthogonal_acyclic_toHomotopyCategory_regularModule A
  have hExt : kProj A (extG C (regularModule A)) := kProj_extG hC hA
  let e1 := (restrictExtIso (baseHom D₂.algebra) (regularModule D₂.algebra) (regularModule A)).symm ≪≫
    (restrictScalarsFunctor (inclRightDGA D₂.algebra A)).mapIso (dgExtModule_regular_iso D₂.algebra A)
  let sw : (D₂.algebra.tensorProduct A).Hom (A.tensorProduct D₂.algebra) := tensorSwap D₂.algebra A
  let swInv : (A.tensorProduct D₂.algebra).Hom (D₂.algebra.tensorProduct A) := tensorSwap A D₂.algebra
  have hsw_comp : ∀ z, sw.toAlgebraHom (swInv.toAlgebraHom z) = z := fun z ↦ by
    obtain ⟨t, rfl⟩ := (GradedTensorProduct.of R A.grading D₂.algebra.grading).surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul a b =>
      rw [tensorSwap_tmul, map_mul]
      have hR : sw.toAlgebraHom ((tensorInclRight D₂.algebra A).toAlgebraHom a) =
          (tensorInclLeft A D₂.algebra).toAlgebraHom a := by
        have h1 := tensorInclLeft_mul_right D₂.algebra A 1 a
        rw [map_one, one_mul] at h1
        rw [h1, tensorSwap_tmul, map_one, one_mul]
      have hL : sw.toAlgebraHom ((tensorInclLeft D₂.algebra A).toAlgebraHom b) =
          (tensorInclRight A D₂.algebra).toAlgebraHom b := by
        have h1 := tensorInclLeft_mul_right D₂.algebra A b 1
        rw [map_one, mul_one] at h1
        rw [h1, tensorSwap_tmul, map_one, mul_one]
      rw [hR, hL, tensorInclLeft_mul_right]
  have hswInv_comp : ∀ z, swInv.toAlgebraHom (sw.toAlgebraHom z) = z := fun z ↦ by
    obtain ⟨t, rfl⟩ := (GradedTensorProduct.of R D₂.algebra.grading A.grading).surjective z
    induction t using TensorProduct.induction_on with
    | zero => simp [map_zero]
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul b a =>
      rw [tensorSwap_tmul, map_mul]
      have hR : swInv.toAlgebraHom ((tensorInclRight A D₂.algebra).toAlgebraHom b) =
          (tensorInclLeft D₂.algebra A).toAlgebraHom b := by
        have h1 := tensorInclLeft_mul_right A D₂.algebra 1 b
        rw [map_one, one_mul] at h1
        rw [h1, tensorSwap_tmul, map_one, one_mul]
      have hL : swInv.toAlgebraHom ((tensorInclLeft A D₂.algebra).toAlgebraHom a) =
          (tensorInclRight D₂.algebra A).toAlgebraHom a := by
        have h1 := tensorInclLeft_mul_right A D₂.algebra a 1
        rw [map_one, mul_one] at h1
        rw [h1, tensorSwap_tmul, map_one, mul_one]
      rw [hR, hL, tensorInclLeft_mul_right]
  let e2 : restrictScalars (inclRightDGA D₂.algebra A) (regularModule (D₂.algebra.tensorProduct A)) ≅
      restrictScalars (tensorInclLeft A D₂.algebra) (regularModule (A.tensorProduct D₂.algebra)) :=
    { hom :=
        { toFun := sw.toAlgebraHom.toLinearMap
          map_smul := fun x a ↦ by
            let xv : (D₂.algebra.tensorProduct A).A := x
            change sw.toAlgebraHom (xv * (tensorInclRight D₂.algebra A).toAlgebraHom a) =
              sw.toAlgebraHom xv * (tensorInclLeft A D₂.algebra).toAlgebraHom a
            rw [map_mul]; congr 1
            have h1 := tensorInclLeft_mul_right D₂.algebra A 1 a
            rw [map_one, one_mul] at h1
            rw [h1, tensorSwap_tmul, map_one, one_mul]
          map_grading := sw.map_grading
          map_d := LinearMap.ext fun (x : (D₂.algebra.tensorProduct A).A) ↦ sw.map_d x }
      inv :=
        { toFun := swInv.toAlgebraHom.toLinearMap
          map_smul := fun x a ↦ by
            let xv : (A.tensorProduct D₂.algebra).A := x
            change swInv.toAlgebraHom (xv * (tensorInclLeft A D₂.algebra).toAlgebraHom a) =
              swInv.toAlgebraHom xv * (tensorInclRight D₂.algebra A).toAlgebraHom a
            rw [map_mul]; congr 1
            have h1 := tensorInclLeft_mul_right A D₂.algebra a 1
            rw [map_one, mul_one] at h1
            rw [h1, tensorSwap_tmul, map_one, mul_one]
          map_grading := swInv.map_grading
          map_d := LinearMap.ext fun (x : (A.tensorProduct D₂.algebra).A) ↦ swInv.map_d x }
      hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ hswInv_comp x)
      inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ hsw_comp x) }
  exact (acyclic' A).leftOrthogonal.prop_of_iso ((toHomotopyCategory A).mapIso (e1 ≪≫ e2)) hExt

end KProjHelpers

/-! ## Section 4: Essential surjectivity and derived equivalence of `shuffleSuccBim1` -/

section EssSurj

variable {R : Type} [CommRing R]

/-- Subtract a strict DG map `c : shift M 1 ⟶ N` from a null-homotopy `H : Homotopy g 0`. -/
def subNullHomotopy {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} {g : M ⟶ N}
    (H : Homotopy g 0) (c : DifferentialGradedModule.shift M 1 ⟶ N) : Homotopy g 0 where
  toLinearMap :=
    { toFun := fun x ↦ H.toLinearMap x - c.toFun x
      map_add' := fun x y ↦ by rw [map_add, c.toFun.map_add]; abel
      map_smul' := fun a x ↦ by
        letI := M.rmodule; letI := N.rmodule
        have hH := H.toLinearMap.map_smul a x
        have hc := c.map_smul x a.unop
        change H.toLinearMap (a • x) - c.toFun (a • x) = a • (H.toLinearMap x - c.toFun x)
        rw [show H.toLinearMap (a • x) = a • H.toLinearMap x from hH,
          show c.toFun (a • x) = a • c.toFun x from hc, smul_sub] }
  map_grading := fun p x hx ↦
    Submodule.sub_mem _ (H.map_grading p x hx)
      (by have hc := c.map_grading (p - 1) x (M.mem_grading_congr (by ring) hx); exact hc)
  homotopy_eq := fun x ↦ by
    have hH := H.homotopy_eq x
    have hcd : c.toFun (((1 : ℤ).negOnePow : ℤ) • M.d x) = N.d (c.toFun x) :=
      LinearMap.congr_fun c.map_d x
    rw [Int.negOnePow_one, Units.val_neg, Units.val_one, neg_one_zsmul, map_neg] at hcd
    have hcd' : N.d (c.toFun x) = -c.toFun (M.d x) := hcd.symm
    change g.toFun x - (0 : M ⟶ N).toFun x = N.d (H.toLinearMap x - c.toFun x) + (H.toLinearMap (M.d x) - c.toFun (M.d x))
    rw [map_sub, hcd', hH]; abel

lemma isIso_of_retract_hom {C : Type*} [Category C] {X' X Y' Y : C}
    (iX : X' ⟶ X) (rX : X ⟶ X') (hX : iX ≫ rX = 𝟙 X')
    (iY : Y' ⟶ Y) (rY : Y ⟶ Y') (hY : iY ≫ rY = 𝟙 Y')
    (f' : X' ⟶ Y') (f : X ⟶ Y) [IsIso f]
    (hi : f' ≫ iY = iX ≫ f) (hr : rX ≫ f' = f ≫ rY) : IsIso f' :=
  ⟨iY ≫ inv f ≫ rX,
    by calc f' ≫ iY ≫ inv f ≫ rX = (f' ≫ iY) ≫ inv f ≫ rX := by rw [Category.assoc]
         _ = (iX ≫ f) ≫ inv f ≫ rX := by rw [hi]
         _ = iX ≫ (f ≫ inv f) ≫ rX := by rw [Category.assoc, Category.assoc]
         _ = 𝟙 X' := by rw [IsIso.hom_inv_id, Category.id_comp, hX],
    by calc (iY ≫ inv f ≫ rX) ≫ f' = iY ≫ inv f ≫ (rX ≫ f') := by rw [Category.assoc, Category.assoc]
         _ = iY ≫ inv f ≫ (f ≫ rY) := by rw [hr]
         _ = iY ≫ (inv f ≫ f) ≫ rY := by rw [← Category.assoc (inv f)]
         _ = 𝟙 Y' := by rw [IsIso.inv_hom_id, Category.id_comp, hY]⟩

lemma isIso_tensorCornerMap {D₁ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (fg : B₁.Hom D₁) (e : B₂.A) (he : e ∈ B₂.grading 0) (hid : e * e = e) (hd : B₂.d e = 0)
    {X Y : DifferentialGradedModule.{0, 0, 0} (D₁.tensorProduct B₂)} (f : X ⟶ Y)
    (hf : IsIso ((toD' (D₁.tensorProduct B₂)).map f)) :
    IsIso ((toD' B₁).map (tensorCornerMap fg e he hid hd f)) := by
  let A := D₁.tensorProduct B₂
  let ψ := (tensorInclLeft D₁ B₂).comp fg
  let eA := (tensorInclRight D₁ B₂).toAlgebraHom e
  have hqi : QuasiIso ((forgetToCochainComplex A).map f) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mp hf
  have hre_qi : QuasiIso ((forgetToCochainComplex B₁).map (restrictMap ψ f)) := hqi
  haveI : IsIso ((toD' B₁).map (restrictMap ψ f)) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hre_qi
  let incl (M : DifferentialGradedModule.{0, 0, 0} A) :
      tensorCornerMod fg e he hid hd M ⟶ restrictScalars ψ M :=
    { toFun := Submodule.subtype _, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hx ↦ hx, map_d := rfl }
  let retr (M : DifferentialGradedModule.{0, 0, 0} A) :
      restrictScalars ψ M ⟶ tensorCornerMod fg e he hid hd M :=
    { toFun :=
        { toFun := fun m ↦ ⟨M.rmodule.smul (op eA) (m : M.M), by
            letI := M.rmodule; let mv : M.M := m
            change op eA • (op eA • mv) = op eA • mv; rw [← mul_smul, ← op_mul, ← map_mul, hid]⟩
          map_add' := fun x y ↦ Subtype.ext (M.rmodule.smul_add (op eA) (x : M.M) (y : M.M))
          map_smul' := fun r x ↦ Subtype.ext (rmod_smul_comm_R M eA r (x : M.M)) }
      map_smul := fun m b ↦ Subtype.ext (by
        letI := M.rmodule; let mv : M.M := m
        change op eA • (op (ψ.toAlgebraHom b) • mv) = op (ψ.toAlgebraHom b) • (op eA • mv)
        rw [← mul_smul, ← mul_smul, ← op_mul, ← op_mul]
        congr 2
        change (tensorInclLeft D₁ B₂).toAlgebraHom (fg.toAlgebraHom b) * eA =
          eA * (tensorInclLeft D₁ B₂).toAlgebraHom (fg.toAlgebraHom b)
        generalize fg.toAlgebraHom b = u
        induction u using DirectSum.Decomposition.inductionOn D₁.grading with
        | zero => simp [map_zero]
        | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
        | @homogeneous p u =>
          have hc := tensorInclRight_mul_left_comm' R u.2 he
          rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc; exact hc.symm)
      map_grading := fun p m hm ↦ by
        have h := M.smul_mem p 0 (m : M.M) eA hm (rightIdem_mem he); rwa [add_zero] at h
      map_d := LinearMap.ext fun m ↦ Subtype.ext (by
        letI := M.rmodule; let mv : M.M := m
        have hdeA : A.d eA = 0 := ((tensorInclRight D₁ B₂).map_d e).symm.trans (by rw [hd, map_zero])
        change op eA • M.d mv = M.d (op eA • mv)
        induction mv using DirectSum.Decomposition.inductionOn M.grading with
        | zero => simp [map_zero]
        | add a b ha hb => simp only [map_add, smul_add, ha, hb]
        | @homogeneous p u =>
          rw [M.leibniz p 0 u.1 eA u.2 (rightIdem_mem he), hdeA, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]) }
  refine isIso_of_retract_hom ((toD' B₁).map (incl X)) ((toD' B₁).map (retr X))
    (by rw [← (toD' B₁).map_comp]; convert (toD' B₁).map_id _; exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext x.2))
    ((toD' B₁).map (incl Y)) ((toD' B₁).map (retr Y))
    (by rw [← (toD' B₁).map_comp]; convert (toD' B₁).map_id _; exact DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ Subtype.ext y.2))
    ((toD' B₁).map (tensorCornerMap fg e he hid hd f)) ((toD' B₁).map (restrictMap ψ f))
    (by rw [← (toD' B₁).map_comp, ← (toD' B₁).map_comp]; rfl)
    (by rw [← (toD' B₁).map_comp, ← (toD' B₁).map_comp]
        exact congrArg (toD' B₁).map (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (f.map_smul (x : X.M) eA))))

lemma kProj_tensorCorner {D₁ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    (fg : B₁.Hom D₁) (hfg : kProj B₁ (restrictScalars fg (regularModule D₁)))
    (hD₁ : kProj D₁ (restrictScalars (tensorInclLeft D₁ B₂) (regularModule (D₁.tensorProduct B₂))))
    (e : B₂.A) (he : e ∈ B₂.grading 0) (hid : e * e = e) (hd : B₂.d e = 0)
    {M : DifferentialGradedModule.{0, 0, 0} (D₁.tensorProduct B₂)}
    (hM : kProj (D₁.tensorProduct B₂) M) :
    kProj B₁ (tensorCornerMod fg e he hid hd M) := by
  refine kProj_idemRight ((tensorInclLeft D₁ B₂).comp fg) _ _ _ _ _ M ?_
  let eIso : restrictScalars fg (restrictScalars (tensorInclLeft D₁ B₂) M) ≅
      restrictScalars ((tensorInclLeft D₁ B₂).comp fg) M :=
    { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hx ↦ hx, map_d := rfl }
      inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ hx ↦ hx, map_d := rfl }
      hom_inv_id := rfl, inv_hom_id := rfl }
  exact (acyclic' B₁).leftOrthogonal.prop_of_iso ((toHomotopyCategory B₁).mapIso eIso)
    (kProj_restrict fg hfg (kProj_restrict (tensorInclLeft D₁ B₂) hD₁ hM))

/-- Strict isomorphism reindexing `tensorCornerMod` along an equality of algebra homomorphisms. -/
def tensorCornerForgetIso {D₁ B₁ B₂ : DifferentialGradedAlgebra.{0, 0} R}
    {fg₁ fg₂ : B₁.Hom D₁} (hfg : fg₁ = fg₂)
    (e : B₂.A) (he : e ∈ B₂.grading 0) (hid : e * e = e) (hd : B₂.d e = 0)
    (X : DifferentialGradedModule.{0, 0, 0} (D₁.tensorProduct B₂)) :
    tensorCornerMod fg₁ e he hid hd X ≅ tensorCornerMod fg₂ e he hid hd X where
  hom :=
    { toFun := { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun x a ↦ Subtype.ext (by subst hfg; rfl)
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  inv :=
    { toFun := { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun x a ↦ Subtype.ext (by subst hfg; rfl)
      map_grading := fun _ _ hx ↦ hx
      map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- Functoriality of `twistRowMod` on isomorphisms. -/
def twistRowMapIso {S B : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data S ι) (ρ : B.Hom (TwistEnd.dga T))
    {M N : DifferentialGradedModule.{0, 0, 0} S} (e : M ≅ N) :
    twistRowMod T M ρ ≅ twistRowMod T N ρ where
  hom := twistRowMap T ρ e.hom
  inv := twistRowMap T ρ e.inv
  hom_inv_id := by rw [← twistRowMap_comp, e.hom_inv_id, twistRowMap_id]
  inv_hom_id := by rw [← twistRowMap_comp, e.inv_hom_id, twistRowMap_id]

lemma qTensorLeftHom_val_right_deg0 {n₂ : ℕ} (Q₂₀ : Quiver.{0} (Fin n₂)) (D₂₀ : @QuiverDGData R _ n₂ Q₂₀)
    (b : (qAlg R Q₂₀ D₂₀).A) (hb : b ∈ (qAlg R Q₂₀ D₂₀).grading 0) (j i : SuccIdx) :
    TwistEnd.val (qTensorLeftData R Q₂₀ D₂₀)
        ((qTensorLeftHom R Q₂₀ D₂₀).toAlgebraHom ((tensorInclRight (p1LocV R true) (qAlg R Q₂₀ D₂₀)).toAlgebraHom b)) j i =
      if j = i then (qTensorLeftData R Q₂₀ D₂₀).f i * (tensorInclRight (p1LocU R true) (qAlg R Q₂₀ D₂₀)).toAlgebraHom b else 0 := by
  let B₂ := qAlg R Q₂₀ D₂₀
  have h1 := tensorInclLeft_mul_right (p1LocV R true) B₂ 1 b
  rw [map_one, one_mul] at h1
  have hb_eq : (qTensorLeftHom R Q₂₀ D₂₀).toAlgebraHom ((tensorInclRight (p1LocV R true) B₂).toAlgebraHom b) =
      (twistEndDiagHom (qTensorLeftData R Q₂₀ D₂₀)
        (tensorInclRight (p1LocU R true) B₂) (@tensorLeft_hcf R _ n₂ Q₂₀ D₂₀)
        (@tensorLeft_hcd R _ n₂ Q₂₀ D₂₀)).toAlgebraHom b := by
    rw [h1, qTensorLeftHom, tensorLeftHom, tensorLift_toAlgebraHom]
    exact (tensorLiftAlgebraHom_tmul _ (1 : (p1LocV R true).A) b).trans (by rw [map_one, one_mul])
  rw [hb_eq]
  have h := twistEndDiagHom_apply_homog (qTensorLeftData R Q₂₀ D₂₀) (tensorInclRight (p1LocU R true) B₂)
    (@tensorLeft_hcf R _ n₂ Q₂₀ D₂₀) (@tensorLeft_hcd R _ n₂ Q₂₀ D₂₀) hb j i
  simp only [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at h; exact h

/-- Entrywise corner isomorphism for `qTensorLeftBim`: `(twistRowMod TA X ρA) · (1 ⊗ e_v) ≅ twistRowMod T₀ (X · (1 ⊗ e_v)) ρ₀`. -/
def qTensorLeftRow_corner_iso {n₂ : ℕ} (Q₂₀ : Quiver.{0} (Fin n₂)) (D₂₀ : @QuiverDGData R _ n₂ Q₂₀)
    (e : (qAlg R Q₂₀ D₂₀).A) (he : e ∈ (qAlg R Q₂₀ D₂₀).grading 0) (hid : e * e = e)
    (hd : (qAlg R Q₂₀ D₂₀).d e = 0)
    (X : DifferentialGradedModule.{0, 0, 0} ((p1LocU R true).tensorProduct (qAlg R Q₂₀ D₂₀))) :
    tensorCornerMod (p1LocForgetV R) e he hid hd (twistRowMod (qTensorLeftData R Q₂₀ D₂₀) X (qTensorLeftHom R Q₂₀ D₂₀)) ≅
      twistRowMod (p1SuccDataU R false) (tensorCornerMod (p1LocForgetU R) e he hid hd X) (p1SuccHom R false) := by
  let B₂ := qAlg R Q₂₀ D₂₀
  refine twistRow_idemRight_iso (qTensorLeftData R Q₂₀ D₂₀) (p1SuccDataU R false)
    (qTensorLeftHom R Q₂₀ D₂₀) (p1SuccHom R false)
    ((tensorInclLeft (p1LocU R true) B₂).comp (p1LocForgetU R))
    ((tensorInclLeft (p1LocV R true) B₂).comp (p1LocForgetV R))
    ((tensorInclRight (p1LocU R true) B₂).toAlgebraHom e) (rightIdem_mem he) (by rw [← map_mul, hid])
    (((tensorInclRight (p1LocU R true) B₂).map_d e).symm.trans (by rw [hd, map_zero]))
    (fun b ↦ by
      change (tensorInclLeft (p1LocU R true) B₂).toAlgebraHom ((p1LocForgetU R).toAlgebraHom b) *
          (tensorInclRight (p1LocU R true) B₂).toAlgebraHom e =
        (tensorInclRight (p1LocU R true) B₂).toAlgebraHom e *
          (tensorInclLeft (p1LocU R true) B₂).toAlgebraHom ((p1LocForgetU R).toAlgebraHom b)
      generalize (p1LocForgetU R).toAlgebraHom b = u
      induction u using DirectSum.Decomposition.inductionOn (p1LocU R true).grading with
      | zero => simp [map_zero]
      | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
      | @homogeneous m u =>
        have hc := tensorInclRight_mul_left_comm' R u.2 he
        rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc; exact hc.symm)
    ((tensorInclRight (p1LocV R true) B₂).toAlgebraHom e) (rightIdem_mem he) (by rw [← map_mul, hid])
    (((tensorInclRight (p1LocV R true) B₂).map_d e).symm.trans (by rw [hd, map_zero]))
    (fun b ↦ by
      change (tensorInclLeft (p1LocV R true) B₂).toAlgebraHom ((p1LocForgetV R).toAlgebraHom b) *
          (tensorInclRight (p1LocV R true) B₂).toAlgebraHom e =
        (tensorInclRight (p1LocV R true) B₂).toAlgebraHom e *
          (tensorInclLeft (p1LocV R true) B₂).toAlgebraHom ((p1LocForgetV R).toAlgebraHom b)
      generalize (p1LocForgetV R).toAlgebraHom b = u
      induction u using DirectSum.Decomposition.inductionOn (p1LocV R true).grading with
      | zero => simp [map_zero]
      | add a b ha hb => simp only [map_add, add_mul, mul_add, ha, hb]
      | @homogeneous m u =>
        have hc := tensorInclRight_mul_left_comm' R u.2 he
        rw [mul_zero, Int.negOnePow_zero, Units.val_one, one_zsmul] at hc; exact hc.symm)
    (fun _ ↦ rfl)
    (fun j ↦ congrArg (tensorInclLeft (p1LocU R true) B₂).toAlgebraHom (p1LocForgetU_succF R j))
    (fun j i ↦ congrArg (tensorInclLeft (p1LocU R true) B₂).toAlgebraHom (p1LocForgetU_succDelta R j i))
    (fun j i ↦ qTensorLeftHom_val_right_deg0 Q₂₀ D₂₀ e he j i)
    (fun a j i ↦ by
      have hf := congrArg (fun g ↦ TwistEnd.val (p1SuccDataU R true) (g.toAlgebraHom a) j i) (p1SuccHom_forget R)
      have h1 := tensorInclLeft_mul_right (p1LocV R true) B₂ ((p1LocForgetV R).toAlgebraHom a) 1
      rw [map_one, mul_one] at h1
      have hL : (qTensorLeftHom R Q₂₀ D₂₀).toAlgebraHom ((tensorInclLeft (p1LocV R true) B₂).toAlgebraHom ((p1LocForgetV R).toAlgebraHom a)) =
          ((TwistEnd.pushHom (tensorInclLeft (p1LocU R true) B₂) (p1SuccDataU R true)).comp (p1SuccHom R true)).toAlgebraHom ((p1LocForgetV R).toAlgebraHom a) := by
        rw [h1, qTensorLeftHom, tensorLeftHom, tensorLift_toAlgebraHom]
        exact (tensorLiftAlgebraHom_tmul _ ((p1LocForgetV R).toAlgebraHom a) (1 : B₂.A)).trans (by rw [map_one, mul_one])
      exact (congrArg (fun M ↦ TwistEnd.val (qTensorLeftData R Q₂₀ D₂₀) M j i) hL).trans
        (congrArg (tensorInclLeft (p1LocU R true) B₂).toAlgebraHom hf))
    X

set_option maxHeartbeats 800000 in
/-- **Derived equivalence of `shuffleSuccBim1`:** under the 1-coordinate Proposition 3.9 hypotheses
(`hEquiv1` and `hFF0`), the first-coordinate shuffle successor bimodule gives a derived equivalence. -/
theorem shuffleSuccBim1_equiv
    {n₂ : ℕ} (Q₂₀ : Quiver.{0} (Fin n₂)) (D₂₀ : @QuiverDGData R _ n₂ Q₂₀)
    [Q₂ : Quiver.{0} (Fin n₂)] (D₂ : QuiverDGData R (n := n₂))
    (isPin₂ : ∀ {i j : Fin n₂}, Q₂.Hom i j → Bool)
    (hpf₂ : ∀ {i j : Fin n₂} (e : Q₂.Hom i j), IsPinFree isPin₂ (D₂.boundary e))
    (P₁U : @PinFreeSub R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R))
    (P₁V : @PinFreeSub R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
      (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R))
    (P₂ : SinglePinExt R (qAlg R Q₂₀ D₂₀) D₂ isPin₂)
    {wt₂₀ : ∀ {a b : Fin n₂}, Q₂₀.Hom a b → ℕ} (hw₂₀ : @IsWeighted R _ n₂ Q₂₀ wt₂₀ D₂₀)
    {wtU : ∀ {a b : Fin 8}, (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)).Hom a b → ℕ}
    (hwU : @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) wtU (p1DrinUData R))
    {wtV : ∀ {a b : Fin 8}, (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)).Hom a b → ℕ}
    (hwV : @IsWeighted R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)) wtV (p1DrinVData R))
    {wt₂ : ∀ {a b : Fin n₂}, Q₂.Hom a b → ℕ} (hw₂ : IsWeighted R wt₂ D₂)
    (hP₁U : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true))
      (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U = p1LocForgetU R)
    (hP₁V : @PinFreeSub.forget R _ 8 (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true))
      (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V = p1LocForgetV R)
    (hB₁U : kProj (p1LocU R false) (restrictScalars (p1LocForgetU R) (regularModule (p1LocU R true))))
    (hB₁V : kProj (p1LocV R false) (restrictScalars (p1LocForgetV R) (regularModule (p1LocV R true))))
    (hEquiv1 : IsIso (adjD (p1SuccBim R true)).counit ∧ IsIso (adjD (p1SuccBim R true)).unit)
    (hFF0 : ∀ (X Z : derivedCategory' (p1LocU R true)),
      Function.Bijective (fun f : (derivedRestriction (p1LocForgetU R)).obj X ⟶
          (derivedRestriction (p1LocForgetU R)).obj Z ↦ (rHomD (p1SuccBim R false)).map f)) :
    IsIso (adjD (shuffleSuccBim1 R D₂ isPin₂ hpf₂)).counit ∧
      IsIso (adjD (shuffleSuccBim1 R D₂ isPin₂ hpf₂)).unit := by
  have hcounit : IsIso (adjD (shuffleSuccBim1 R D₂ isPin₂ hpf₂)).counit :=
    shuffleSuccBim1_isIso_counit Q₂₀ D₂₀ D₂ isPin₂ hpf₂ P₁U P₁V P₂ hw₂₀ hwU hwV hw₂ hP₁U hP₁V hEquiv1 hFF0
  refine ⟨hcounit, ?_⟩
  let QU := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)
  let QV := @drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10 ⊕ Fin 2) (p1TestsV R true)
  let B₂ := qAlg R Q₂₀ D₂₀
  let AU := (p1LocU R true).tensorProduct B₂
  let AV := (p1LocV R true).tensorProduct B₂
  let SU := @shuffleDGA2 R _ 8 n₂ QU Q₂ (p1DrinUData R) D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂
  let SV := @shuffleDGA2 R _ 8 n₂ QV Q₂ (p1DrinVData R) D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂
  let φU := @shufInclA R _ 8 n₂ QU Q₂ (p1DrinUData R) B₂ D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂
  let φV := @shufInclA R _ 8 n₂ QV Q₂ (p1DrinVData R) B₂ D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
  let T₁ := shuffleSuccData1 R D₂ isPin₂ hpf₂
  let ρ₁ := shuffleSuccHom1 R D₂ isPin₂ hpf₂
  let P₁ := shuffleSuccBim1 R D₂ isPin₂ hpf₂
  let TA := qTensorLeftData R Q₂₀ D₂₀
  let ρA := qTensorLeftHom R Q₂₀ D₂₀
  let PA := qTensorLeftBim R Q₂₀ D₂₀
  let T₀ := p1SuccDataU R false
  let ρ₀ := p1SuccHom R false
  let P₀ := p1SuccBim R false
  have hT₁_wt : ∀ j i, T₁.δ j i ≠ 0 → SuccIdx.wt j < SuccIdx.wt i := shuffleSuccData1_wt R D₂ isPin₂ hpf₂
  have hTA_wt : ∀ j i, TA.δ j i ≠ 0 → SuccIdx.wt j < SuccIdx.wt i := fun j i h ↦
    p1SuccDataU_wt R true j i fun h0 ↦ h (by
      change (tensorInclLeft (p1LocU R true) B₂).toAlgebraHom ((p1SuccDataU R true).δ j i) = 0; rw [h0, map_zero])
  haveI : IsCompactObject.{0} ((derivedTensorFunctor P₁).obj
      ((toHomotopyCategory SV ⋙ (quasiIsomorphisms' SV).Q).obj (regularModule SV))) :=
    isCompactObject_of_iso (derivedTensorRegularIso P₁) (TwistCol.isCompact T₁ SuccIdx.wt hT₁_wt)
  haveI : (rHomD P₁).Additive := (adjD P₁).right_adjoint_additive
  refine isIso_unit_of_regular P₁ ?_
  let Y := regularModule SV
  obtain ⟨Qmod, q, hq_qi, hQmod⟩ := exists_quasiIso_leftOrthogonal_acyclic AV (restrictScalars φV Y)
  have hq_iso : IsIso ((toD' AV).map q) := (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hq_qi
  have hPA_equiv := @tensorLeftBim_equiv R _ n₂ Q₂₀ D₂₀ wt₂₀ hw₂₀ hEquiv1
  haveI : IsIso (adjD PA).unit := hPA_equiv.2
  let ZU := (derivedTensorFunctor PA).obj ((toD' AV).obj (restrictScalars φV Y))
  let X₀ : DifferentialGradedModule.{0, 0, 0} AU := (((quasiIsomorphisms' AU).Q).objPreimage ZU).as
  have eX₀ : (toD' AU).obj X₀ ≅ ZU := ((quasiIsomorphisms' AU).Q).objObjPreimageIso ZU
  obtain ⟨Xmod, pX, hpX_qi, hXmod⟩ := exists_quasiIso_leftOrthogonal_acyclic AU X₀
  have hpX_iso : IsIso ((toD' AU).map pX) := (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hpX_qi
  let eX : (toD' AU).obj Xmod ≅ ZU := asIso ((toD' AU).map pX) ≪≫ eX₀
  let eA : (toD' AV).obj (restrictScalars φV Y) ≅ (toD' AV).obj (twistRowMod TA Xmod ρA) :=
    asIso ((adjD PA).unit.app ((toD' AV).obj (restrictScalars φV Y))) ≪≫
      ((rHomD PA).mapIso eX.symm) ≪≫ (twistRowDerivedIso TA Xmod SuccIdx.wt hTA_wt ρA).symm
  obtain ⟨r, hr⟩ := exists_map_eq hQmod ((toD' AV).map q ≫ eA.hom)
  have hr_iso : IsIso ((toD' AV).map r) := by rw [hr]; infer_instance
  -- Suffices to produce `U : DGM SU` with `(toD' SV).obj Y ≅ (toD' SV).obj (twistRowMod T₁ U ρ₁)`.
  have hlift : ∃ U : DifferentialGradedModule.{0, 0, 0} SU,
      Nonempty ((toD' SV).obj Y ≅ (toD' SV).obj (twistRowMod T₁ U ρ₁)) := by
    let fgU := @PinFreeSub.forget R _ 8 QU (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U
    let fgV := @PinFreeSub.forget R _ 8 QV (p1LocV R false) (p1DrinVData R) (p1DrinVIsPin R) P₁V
    have hT₀_wt : ∀ j i, T₀.δ j i ≠ 0 → SuccIdx.wt j < SuccIdx.wt i := p1SuccDataU_wt R false
    have hAU_left : kProj (p1LocU R true) (restrictScalars (tensorInclLeft (p1LocU R true) B₂) (regularModule AU)) :=
      @kProj_tensor_left_of_isWeighted R _ (p1LocU R true) n₂ Q₂₀ wt₂₀ D₂₀ hw₂₀
    have hAV_left : kProj (p1LocV R true) (restrictScalars (tensorInclLeft (p1LocV R true) B₂) (regularModule AV)) :=
      @kProj_tensor_left_of_isWeighted R _ (p1LocV R true) n₂ Q₂₀ wt₂₀ D₂₀ hw₂₀
    have hQ₄_kProj : kProj (p1LocV R false)
        (tensorCornerMod P₁V.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) Qmod) := by
      rw [hP₁V]; exact kProj_tensorCorner (p1LocForgetV R) hB₁V hAV_left _ _ _ _ hQmod
    have hX₄_kProj : kProj (p1LocU R false)
        (tensorCornerMod (@PinFreeSub.forget R _ 8 QU (p1LocU R false) (p1DrinUData R) (p1DrinUIsPin R) P₁U)
          (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) Xmod) := by
      rw [hP₁U]; exact kProj_tensorCorner (p1LocForgetU R) hB₁U hAU_left _ _ _ _ hXmod
    -- Step A: lift `etaHomotopy Y` across `q` to `HQ : Homotopy (pinBdryMap P₁V P₂ Qmod) 0`.
    let q₄ := tensorCornerMap P₁V.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) q
    let q₅ := tensorCornerMap P₁V.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) q
    haveI : IsIso ((toD' (p1LocV R false)).map q₄) := isIso_tensorCornerMap _ _ _ _ _ q hq_iso
    haveI : IsIso ((toD' (p1LocV R false)).map q₅) := isIso_tensorCornerMap _ _ _ _ _ q hq_iso
    have hbdry_Y0 : (toD' (p1LocV R false)).map (@pinBdryMap R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ P₁V P₂ (restrictScalars φV Y)) = 0 :=
      (map_eq_of_homotopic ⟨@etaHomotopy R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Y⟩).trans
        (Functor.map_zero _ _ _)
    have hbdry_Q_nat : @pinBdryMap R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ P₁V P₂ Qmod ≫ q₅ =
        q₄ ≫ @pinBdryMap R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ P₁V P₂ (restrictScalars φV Y) :=
      DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (q.map_smul x.1 _))
    have hbdry_Q0 : (toD' (p1LocV R false)).map (@pinBdryMap R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ P₁V P₂ Qmod) = 0 := by
      refine (cancel_mono ((toD' (p1LocV R false)).map q₅)).mp ?_
      rw [← (toD' (p1LocV R false)).map_comp, hbdry_Q_nat, (toD' (p1LocV R false)).map_comp, hbdry_Y0,
        Limits.comp_zero, Limits.zero_comp]
    obtain ⟨H₀⟩ := homotopic_of_map_eq hQ₄_kProj (hbdry_Q0.trans (Functor.map_zero _ _ _).symm)
    let obs₁ := @pinObstruction R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod Y q H₀
    obtain ⟨c₁, hc₁⟩ := exists_map_eq (kProj_shift hQ₄_kProj 1)
      ((toD' (p1LocV R false)).map obs₁ ≫ inv ((toD' (p1LocV R false)).map q₅))
    let HQ := subNullHomotopy H₀ c₁
    have hobs₁_eq : @pinObstruction R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod Y q HQ =
        obs₁ - c₁ ≫ q₅ := eq_sub_of_add_eq (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
      dsimp only [pinObstruction, obs₁, HQ, subNullHomotopy, LinearMap.coe_mk, AddHom.coe_mk]
      change (q₅.toFun (H₀.toLinearMap x - c₁.toFun x) -
          (@etaHomotopy R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Y).toLinearMap (q₄.toFun x)) +
        q₅.toFun (c₁.toFun x) =
        q₅.toFun (H₀.toLinearMap x) -
          (@etaHomotopy R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Y).toLinearMap (q₄.toFun x)
      rw [q₅.toFun.map_sub]; abel))
    have hobs₁_0 : (toD' (p1LocV R false)).map
        (@pinObstruction R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod Y q HQ) = 0 := by
      rw [hobs₁_eq, Functor.map_sub, (toD' (p1LocV R false)).map_comp, hc₁, Category.assoc,
        IsIso.inv_hom_id, Category.comp_id, sub_self]
    let YQ := @extendByPin R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod HQ
    obtain ⟨eYQ_Y⟩ := @extendByPin_iso_of_strict_qi R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂
      (p1DrinV_pinFree R) hpf₂ wtV wt₂ hwV hw₂ P₁V P₂ Qmod YQ Y
      (@extendByPin_restrictA_iso R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod HQ)
      q hq_iso HQ
      (@extendByPin_eta_act R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod HQ)
      hobs₁_0
    -- Step B: lift `HQ` across `r` + `hFF0` to `HX : Homotopy (pinBdryMap P₁U P₂ Xmod) 0`.
    have hFF0_mod : ∀ (M₁ M₂ : DifferentialGradedModule.{0, 0, 0} (p1LocU R true)),
        Function.Bijective (fun f : (toD' (p1LocU R false)).obj (restrictScalars (p1LocForgetU R) M₁) ⟶
            (toD' (p1LocU R false)).obj (restrictScalars (p1LocForgetU R) M₂) ↦ (rHomD P₀).map f) := fun M₁ M₂ ↦
      bijective_map_of_iso_src (rHomD P₀) (derivedRestrictionObjIso (p1LocForgetU R) M₁) _
        (bijective_map_of_iso _ (derivedRestrictionObjIso (p1LocForgetU R) M₂)
          (hFF0 ((toDerivedCategory' (p1LocU R true)).obj M₁) ((toDerivedCategory' (p1LocU R true)).obj M₂)))
    -- Use `hP₁U` and `hP₁V` to rewrite `P₁U.forget` and `P₁V.forget` to `p1LocForgetU/V`.
    let eR₄ := qTensorLeftRow_corner_iso Q₂₀ D₂₀ (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) Xmod
    let eR₅ := qTensorLeftRow_corner_iso Q₂₀ D₂₀ (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) Xmod
    let bdX := @pinBdryMap R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod
    let bdR := @pinBdryMap R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ P₁V P₂ (twistRowMod TA Xmod ρA)
    let r₄ := tensorCornerMap P₁V.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) r
    let r₅ := tensorCornerMap P₁V.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) r
    haveI : IsIso ((toD' (p1LocV R false)).map r₄) := isIso_tensorCornerMap _ _ _ _ _ r hr_iso
    haveI : IsIso ((toD' (p1LocV R false)).map r₅) := isIso_tensorCornerMap _ _ _ _ _ r hr_iso
    have hbdry_R0 : (toD' (p1LocV R false)).map bdR = 0 := by
      refine (cancel_epi ((toD' (p1LocV R false)).map r₄)).mp ?_
      rw [← (toD' (p1LocV R false)).map_comp,
        show r₄ ≫ bdR = @pinBdryMap R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ P₁V P₂ Qmod ≫ r₅ from
          DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ Subtype.ext (r.map_smul x.1 _).symm),
        (toD' (p1LocV R false)).map_comp, hbdry_Q0, Limits.zero_comp, Limits.comp_zero]
    let X₄₁ := tensorCornerMod (p1LocU R true).idHom (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) Xmod
    let X₅₁ := tensorCornerMod (p1LocU R true).idHom (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) Xmod
    have hfgU_eq : ∀ a : (p1LocU R false).A, fgU.toAlgebraHom a = (p1LocForgetU R).toAlgebraHom a := fun a ↦
      congrArg (fun h : (p1LocU R false).Hom (p1LocU R true) ↦ h.toAlgebraHom a) hP₁U
    have hfgV_eq : ∀ a : (p1LocV R false).A, fgV.toAlgebraHom a = (p1LocForgetV R).toAlgebraHom a := fun a ↦
      congrArg (fun h : (p1LocV R false).Hom (p1LocV R true) ↦ h.toAlgebraHom a) hP₁V
    let eX₄ : restrictScalars (p1LocForgetU R) X₄₁ ≅
        tensorCornerMod fgU (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) Xmod :=
      { hom := { toFun := { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
                 map_smul := fun x a ↦ Subtype.ext (congrArg (fun u ↦ Xmod.rmodule.smul (op ((tensorInclLeft (p1LocU R true) B₂).toAlgebraHom u)) (x.1 : Xmod.M)) (hfgU_eq a).symm)
                 map_grading := fun _ _ hx ↦ hx, map_d := rfl }
        inv := { toFun := { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
                 map_smul := fun x a ↦ Subtype.ext (congrArg (fun u ↦ Xmod.rmodule.smul (op ((tensorInclLeft (p1LocU R true) B₂).toAlgebraHom u)) (x.1 : Xmod.M)) (hfgU_eq a))
                 map_grading := fun _ _ hx ↦ hx, map_d := rfl }
        hom_inv_id := rfl, inv_hom_id := rfl }
    let eX₅ : restrictScalars (p1LocForgetU R) X₅₁ ≅
        tensorCornerMod fgU (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) Xmod :=
      { hom := { toFun := { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
                 map_smul := fun x a ↦ Subtype.ext (congrArg (fun u ↦ Xmod.rmodule.smul (op ((tensorInclLeft (p1LocU R true) B₂).toAlgebraHom u)) (x.1 : Xmod.M)) (hfgU_eq a).symm)
                 map_grading := fun _ _ hx ↦ hx, map_d := rfl }
        inv := { toFun := { toFun := fun x ↦ ⟨x.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
                 map_smul := fun x a ↦ Subtype.ext (congrArg (fun u ↦ Xmod.rmodule.smul (op ((tensorInclLeft (p1LocU R true) B₂).toAlgebraHom u)) (x.1 : Xmod.M)) (hfgU_eq a))
                 map_grading := fun _ _ hx ↦ hx, map_d := rfl }
        hom_inv_id := rfl, inv_hom_id := rfl }
    let iR₄ := tensorCornerForgetIso hP₁V (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄)
        (twistRowMod TA Xmod ρA) ≪≫ eR₄ ≪≫
        twistRowMapIso T₀ ρ₀ (tensorCornerForgetIso hP₁U (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) Xmod).symm
    let iR₅ := tensorCornerForgetIso hP₁V (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅)
        (twistRowMod TA Xmod ρA) ≪≫ eR₅ ≪≫
        twistRowMapIso T₀ ρ₀ (tensorCornerForgetIso hP₁U (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) Xmod).symm
    haveI : (rHomD P₀).Additive := (adjD P₀).right_adjoint_additive
    haveI : IsIso ((toD' (p1LocU R false)).map eX₄.hom) := ((toD' (p1LocU R false)).mapIso eX₄).isIso_hom
    haveI : IsIso ((toD' (p1LocU R false)).map eX₅.inv) := ((toD' (p1LocU R false)).mapIso eX₅).isIso_inv
    haveI : IsIso ((toD' (p1LocV R false)).map iR₄.hom) := ((toD' (p1LocV R false)).mapIso iR₄).isIso_hom
    haveI : IsIso ((toD' (p1LocV R false)).map iR₅.hom) := ((toD' (p1LocV R false)).mapIso iR₅).isIso_hom
    have hbdry_X0 : (toD' (p1LocU R false)).map bdX = 0 := by
      have hbd_row : (toD' (p1LocV R false)).map (twistRowMap T₀ ρ₀ bdX) = 0 := by
        have hsq : bdR ≫ iR₅.hom = iR₄.hom ≫ twistRowMap T₀ ρ₀ bdX := by
          refine DifferentialGradedModule.Hom.ext (LinearMap.ext fun y ↦ twistRowExt fun i ↦ Subtype.ext ?_)
          change twistRowEnt ((twistRowMod TA Xmod ρA).rmodule.smul
              (op ((tensorInclRight (p1LocV R true) B₂).toAlgebraHom P₂.b)) y.1) i =
            Xmod.rmodule.smul (op ((tensorInclRight (p1LocU R true) B₂).toAlgebraHom P₂.b)) (twistRowEnt y.1 i)
          rw [twistRow_smul_ent]
          have hval : ∀ j, TwistEnd.val TA (ρA.toAlgebraHom ((tensorInclRight (p1LocV R true) B₂).toAlgebraHom P₂.b)) j i =
              if j = i then TA.f i * (tensorInclRight (p1LocU R true) B₂).toAlgebraHom P₂.b else 0 := fun j ↦
            qTensorLeftHom_val_right_deg0 Q₂₀ D₂₀ P₂.b P₂.b_mem j i
          letI := Xmod.rmodule
          change ∑ j, op (TwistEnd.val TA (ρA.toAlgebraHom ((tensorInclRight (p1LocV R true) B₂).toAlgebraHom P₂.b)) j i) •
              twistRowEnt y.1 j = op ((tensorInclRight (p1LocU R true) B₂).toAlgebraHom P₂.b) • twistRowEnt y.1 i
          simp only [hval]
          rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), if_pos rfl, op_mul, mul_smul]
          exact congrArg (op ((tensorInclRight (p1LocU R true) B₂).toAlgebraHom P₂.b) • ·) (y.1.2 i)
        refine (cancel_epi ((toD' (p1LocV R false)).map iR₄.hom)).mp ?_
        rw [← (toD' (p1LocV R false)).map_comp, ← hsq, (toD' (p1LocV R false)).map_comp, hbdry_R0,
          Limits.zero_comp, Limits.comp_zero]
      have hnat := twistRowDerivedIso_natural T₀ SuccIdx.wt hT₀_wt ρ₀ bdX
      rw [hbd_row, Limits.zero_comp] at hnat
      have hr0 : (rHomD P₀).map ((toD' (p1LocU R false)).map bdX) = 0 :=
        (cancel_epi (twistRowDerivedIso T₀ _ SuccIdx.wt hT₀_wt ρ₀).hom).mp (hnat.symm.trans Limits.comp_zero.symm)
      have hr0' : (rHomD P₀).map ((toD' (p1LocU R false)).map eX₄.hom ≫
          (toD' (p1LocU R false)).map bdX ≫ (toD' (p1LocU R false)).map eX₅.inv) = (rHomD P₀).map 0 := by
        rw [Functor.map_comp, Functor.map_comp, hr0, Limits.zero_comp, Limits.comp_zero, Functor.map_zero]
      have hinj := (hFF0_mod X₄₁ X₅₁).1 hr0'
      have h1 := (cancel_epi ((toD' (p1LocU R false)).map eX₄.hom)).mp (hinj.trans Limits.comp_zero.symm)
      exact (cancel_mono ((toD' (p1LocU R false)).map eX₅.inv)).mp (h1.trans Limits.zero_comp.symm)
    obtain ⟨H₁⟩ := homotopic_of_map_eq hX₄_kProj (hbdry_X0.trans (Functor.map_zero _ _ _).symm)
    -- Lift `obs₂` via `hFF0_mod (shift X₄₁ 1) X₅₁` surjectivity to adjust `H₁` to `HX`.
    let eR_rest := @shuffleSuccRow_restrictA_iso R _ n₂ Q₂₀ D₂₀ Q₂ D₂ isPin₂ hpf₂ P₂
      (@extendByPin R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod H₁)
    let eX_rest := @extendByPin_restrictA_iso R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod H₁
    let r₁ : Qmod ⟶ restrictScalars φV (twistRowMod T₁
        (@extendByPin R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod H₁) ρ₁) :=
      r ≫ twistRowMap TA ρA eX_rest.inv ≫ eR_rest.inv
    let obs₂ := @pinObstruction R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod _ r₁ HQ
    let r₁_to_R : restrictScalars φV (twistRowMod T₁
        (@extendByPin R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod H₁) ρ₁) ⟶
        twistRowMod TA Xmod ρA := eR_rest.hom ≫ twistRowMap TA ρA eX_rest.hom
    let sR₄ := tensorCornerMap P₁V.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) r₁ ≫
      tensorCornerMap P₁V.forget (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) r₁_to_R
    haveI : IsIso ((toD' (p1LocV R false)).map (shiftMap (r₄ ≫ iR₄.hom) 1)) := by
      haveI : IsIso ((toD' (p1LocV R false)).map (r₄ ≫ iR₄.hom)) := by
        rw [(toD' (p1LocV R false)).map_comp]; infer_instance
      have hnat := toDShiftIso_natural (r₄ ≫ iR₄.hom)
      have heq : (toD' (p1LocV R false)).map (shiftMap (r₄ ≫ iR₄.hom) 1) =
          (toDShiftIso (p1LocV R false) _).hom ≫ ((toD' (p1LocV R false)).map (r₄ ≫ iR₄.hom))⟦(1 : ℤ)⟧' ≫
            (toDShiftIso (p1LocV R false) _).inv := by
        rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [heq]; infer_instance
    let target : (rHomD P₀).obj ((toD' (p1LocU R false)).obj (restrictScalars (p1LocForgetU R) (DifferentialGradedModule.shift X₄₁ 1))) ⟶
        (rHomD P₀).obj ((toD' (p1LocU R false)).obj (restrictScalars (p1LocForgetU R) X₅₁)) :=
      (rHomD P₀).map ((toD' (p1LocU R false)).map (shiftMap eX₄.hom 1)) ≫
        (twistRowDerivedIso T₀ _ SuccIdx.wt hT₀_wt ρ₀).inv ≫
        (toD' (p1LocV R false)).map (twistRowShiftIso T₀ _ ρ₀ 1).hom ≫
        inv ((toD' (p1LocV R false)).map (shiftMap (r₄ ≫ iR₄.hom) 1)) ≫
        (toD' (p1LocV R false)).map (obs₂ ≫ tensorCornerMap P₁V.forget _ _ _ _ r₁_to_R ≫ iR₅.hom) ≫
        (twistRowDerivedIso T₀ _ SuccIdx.wt hT₀_wt ρ₀).hom ≫
        (rHomD P₀).map ((toD' (p1LocU R false)).map eX₅.inv)
    obtain ⟨u, hu⟩ := (hFF0_mod (DifferentialGradedModule.shift X₄₁ 1) X₅₁).2 target
    obtain ⟨c₂, hc₂⟩ := exists_map_eq (kProj_shift hX₄_kProj 1)
      ((toD' (p1LocU R false)).map (shiftMap eX₄.inv 1) ≫ u ≫ (toD' (p1LocU R false)).map eX₅.hom)
    let HX := subNullHomotopy H₁ (-c₂)
    let UX := @extendByPin R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod HX
    let eR_restX := @shuffleSuccRow_restrictA_iso R _ n₂ Q₂₀ D₂₀ Q₂ D₂ isPin₂ hpf₂ P₂ UX
    let eX_restX := @extendByPin_restrictA_iso R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod HX
    let rX : Qmod ⟶ restrictScalars φV (twistRowMod T₁ UX ρ₁) :=
      r ≫ twistRowMap TA ρA eX_restX.inv ≫ eR_restX.inv
    haveI : IsIso ((toD' AV).map (twistRowMap TA ρA eX_restX.inv)) := by
      let eIso : twistRowMod TA Xmod ρA ≅ twistRowMod TA (restrictScalars φU UX) ρA :=
        { hom := twistRowMap TA ρA eX_restX.inv
          inv := twistRowMap TA ρA eX_restX.hom
          hom_inv_id := by rw [← twistRowMap_comp, eX_restX.inv_hom_id, twistRowMap_id]
          inv_hom_id := by rw [← twistRowMap_comp, eX_restX.hom_inv_id, twistRowMap_id] }
      exact ((toD' AV).mapIso eIso).isIso_hom
    haveI : IsIso ((toD' AV).map (twistRowMap TA ρA eX_restX.hom)) := by
      let eIso : twistRowMod TA (restrictScalars φU UX) ρA ≅ twistRowMod TA Xmod ρA :=
        { hom := twistRowMap TA ρA eX_restX.hom
          inv := twistRowMap TA ρA eX_restX.inv
          hom_inv_id := by rw [← twistRowMap_comp, eX_restX.hom_inv_id, twistRowMap_id]
          inv_hom_id := by rw [← twistRowMap_comp, eX_restX.inv_hom_id, twistRowMap_id] }
      exact ((toD' AV).mapIso eIso).isIso_hom
    have hrX_iso : IsIso ((toD' AV).map rX) := by
      change IsIso ((toD' AV).map (r ≫ twistRowMap TA ρA eX_restX.inv ≫ eR_restX.inv))
      rw [(toD' AV).map_comp, (toD' AV).map_comp]; infer_instance
    have hη_row : ∀ (H : Homotopy bdX 0)
        (y : (twistRowMod T₁ (@extendByPin R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod H) ρ₁).M)
        (i : SuccIdx),
        let UH := @extendByPin R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod H
        let ZH := twistRowMod T₁ UH ρ₁
        let ηV := @shufEta R _ 8 n₂ QV Q₂ (p1DrinVData R) B₂ D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
        let yi : Xmod.M := y.1 i
        twistRowEnt (ZH.rmodule.smul (op ηV) (koszulParity ZH y)) i =
          (H.toLinearMap (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod yi)).1 := by
      intro H y i UH ZH ηV yi; dsimp only [yi]; clear yi
      have hηm : (ofArrow (k := R) P₂.η : pathAlgebra R (Fin n₂)) ∈ D₂.algebra.grading (-1) := by
        rw [← P₂.η_deg]; exact ofArrow_mem_gradeBy D₂.degree P₂.η
      induction y using DirectSum.Decomposition.inductionOn ZH.grading with
      | zero =>
        rw [map_zero]
        have hz : ZH.rmodule.smul (op ηV) 0 = 0 := ZH.rmodule.smul_zero _
        rw [hz]
        change (0 : Xmod.M) = (H.toLinearMap (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod (0 : Xmod.M))).1
        rw [map_zero, map_zero]; rfl
      | add a b ha hb =>
        rw [map_add, show ZH.rmodule.smul (op ηV) (koszulParity ZH a + koszulParity ZH b) =
            ZH.rmodule.smul (op ηV) (koszulParity ZH a) + ZH.rmodule.smul (op ηV) (koszulParity ZH b) from
            ZH.rmodule.smul_add _ _ _]
        exact (show twistRowEnt (_ + _) i = twistRowEnt _ i + twistRowEnt _ i from rfl).trans
          ((congrArg₂ (· + ·) ha hb).trans (by
            change (H.toLinearMap (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod (a.1 i))).1 +
                (H.toLinearMap (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod (b.1 i))).1 =
              (H.toLinearMap (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod (a.1 i + b.1 i))).1
            rw [map_add, map_add]; rfl))
      | @homogeneous p y =>
        rw [koszulParity_of_mem ZH y.2, zsmul_comm_rmod ZH ηV]
        change (p.negOnePow : ℤ) • twistRowEnt (ZH.rmodule.smul (op ηV) y.1) i = _
        rw [twistRow_smul_ent]
        have hval : ∀ j, TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) j i =
            if j = i then (((p1SuccDataU R true).deg i * (-1)).negOnePow : ℤ) •
              (T₁.f i * @shufEta R _ 8 n₂ QU Q₂ (p1DrinUData R) B₂ D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂)
            else 0 := fun j ↦ shuffleSuccHom1_val_inclR_homog R D₂ isPin₂ hpf₂ hηm j i
        letI := UH.rmodule
        change (p.negOnePow : ℤ) • ∑ j, op (TwistEnd.val T₁ (ρ₁.toAlgebraHom ηV) j i) • twistRowEnt y.1 j = _
        simp only [hval]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp), if_pos rfl,
          MulOpposite.op_smul, smul_assoc, op_mul, mul_smul,
          show op (T₁.f i) • twistRowEnt y.1 i = twistRowEnt y.1 i from y.1.2 i,
          show op (@shufEta R _ 8 n₂ QU Q₂ (p1DrinUData R) B₂ D₂ (p1DrinUIsPin R) isPin₂ (p1DrinU_pinFree R) hpf₂ P₂) •
              twistRowEnt y.1 i =
              (H.toLinearMap (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod (koszulParity Xmod (y.1.1 i)))).1 from
            @extendByPin_eta_act R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod H (y.1.1 i)]
        have hyi : (y.1.1 i : Xmod.M) ∈ Xmod.grading (p + (p1SuccDataU R true).deg i) := y.2 i
        rw [koszulParity_of_mem Xmod hyi, map_zsmul,
          show (H.toLinearMap (((p + (p1SuccDataU R true).deg i).negOnePow : ℤ) • _)).1 =
              ((p + (p1SuccDataU R true).deg i).negOnePow : ℤ) • (H.toLinearMap _).1 from by
            rw [← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R, ← smul_one_smul (p1LocU R false).Aᵐᵒᵖ _ _]
            exact congrArg Subtype.val ((H.toLinearMap.map_smul _ _).trans (smul_one_smul _ _ _))]
        change (p.negOnePow : ℤ) • (((p1SuccDataU R true).deg i * (-1)).negOnePow : ℤ) •
            (((p + (p1SuccDataU R true).deg i).negOnePow : ℤ) • _) = _
        rw [smul_smul, smul_smul, ← sgn_add_es, ← sgn_add_es,
          show p + (p1SuccDataU R true).deg i * (-1) + (p + (p1SuccDataU R true).deg i) = p + p by ring,
          Int.negOnePow_even _ ⟨p, rfl⟩, Units.val_one, one_zsmul]
    let rX_to_R : restrictScalars φV (twistRowMod T₁ UX ρ₁) ⟶ twistRowMod TA Xmod ρA :=
      eR_restX.hom ≫ twistRowMap TA ρA eX_restX.hom
    have hrX_to_R_iso : IsIso ((toD' AV).map rX_to_R) := by
      change IsIso ((toD' AV).map (eR_restX.hom ≫ twistRowMap TA ρA eX_restX.hom))
      rw [(toD' AV).map_comp]; infer_instance
    haveI : IsIso ((toD' (p1LocV R false)).map (tensorCornerMap P₁V.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅)
        (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) rX_to_R ≫ iR₅.hom)) := by
      haveI := isIso_tensorCornerMap P₁V.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅) (P₂.idem_idem P₂.v₅)
        (P₂.idem_d P₂.v₅) rX_to_R hrX_to_R_iso
      rw [(toD' (p1LocV R false)).map_comp]; infer_instance
    have hobsX_0 : (toD' (p1LocV R false)).map
        (@pinObstruction R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod
          (twistRowMod T₁ UX ρ₁) rX HQ) = 0 := by
      refine (cancel_mono ((toD' (p1LocV R false)).map (tensorCornerMap P₁V.forget (P₂.idem P₂.v₅) (P₂.idem_mem P₂.v₅)
        (P₂.idem_idem P₂.v₅) (P₂.idem_d P₂.v₅) rX_to_R ≫ iR₅.hom))).mp ?_
      rw [← (toD' (p1LocV R false)).map_comp, Limits.zero_comp]
      have hcX : rX ≫ rX_to_R = r := by
        dsimp only [rX, rX_to_R]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← twistRowMap_comp, eX_restX.inv_hom_id, twistRowMap_id, Category.comp_id]
      have hc1 : r₁ ≫ r₁_to_R = r := by
        dsimp only [r₁, r₁_to_R]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← twistRowMap_comp, eX_rest.inv_hom_id, twistRowMap_id, Category.comp_id]
      have hdiff : @pinObstruction R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod
            (twistRowMod T₁ UX ρ₁) rX HQ ≫
            (tensorCornerMap P₁V.forget _ _ _ _ rX_to_R ≫ iR₅.hom) =
          (obs₂ ≫ tensorCornerMap P₁V.forget _ _ _ _ r₁_to_R ≫ iR₅.hom) -
            shiftMap (r₄ ≫ iR₄.hom) 1 ≫ (twistRowShiftIso T₀ _ ρ₀ 1).inv ≫ twistRowMap T₀ ρ₀ c₂ :=
        eq_sub_of_add_eq (DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ twistRowExt fun i ↦ Subtype.ext (by
          have h1 : ∀ w, twistRowEnt (rX_to_R.toFun (rX.toFun w)) i = twistRowEnt (r.toFun w) i := fun w ↦
            congrArg (fun g : Qmod ⟶ twistRowMod TA Xmod ρA ↦ twistRowEnt (g.toFun w) i) hcX
          have h2 : ∀ w, twistRowEnt (r₁_to_R.toFun (r₁.toFun w)) i = twistRowEnt (r.toFun w) i := fun w ↦
            congrArg (fun g : Qmod ⟶ twistRowMod TA Xmod ρA ↦ twistRowEnt (g.toFun w) i) hc1
          have hrX_ent : (rX.toFun x.1).1 i = (r.toFun x.1).1 i := h1 x.1
          have hr1_ent : (r₁.toFun x.1).1 i = (r.toFun x.1).1 i := h2 x.1
          have hηX := hη_row HX (rX.toFun x.1) i
          have hη1 := hη_row H₁ (r₁.toFun x.1) i
          let U₁ := @extendByPin R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod H₁
          let ηV := @shufEta R _ 8 n₂ QV Q₂ (p1DrinVData R) B₂ D₂ (p1DrinVIsPin R) isPin₂ (p1DrinV_pinFree R) hpf₂ P₂
          let vX : (restrictScalars φV (twistRowMod T₁ UX ρ₁)).M := (twistRowMod T₁ UX ρ₁).rmodule.smul (op ηV) (koszulParity (twistRowMod T₁ UX ρ₁) (rX.toFun x.1))
          let v1 : (restrictScalars φV (twistRowMod T₁ (@extendByPin R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ (p1DrinU_pinFree R) hpf₂ P₁U P₂ Xmod H₁) ρ₁)).M :=
            (twistRowMod T₁ U₁ ρ₁).rmodule.smul (op ηV) (koszulParity (twistRowMod T₁ U₁ ρ₁) (r₁.toFun x.1))
          let sX : Xmod.M := vX.1 i
          let s1 : Xmod.M := v1.1 i
          let xr := twistRowEnt ((twistRowShiftIso T₀ _ ρ₀ 1).inv.toFun (iR₄.hom.toFun (r₄.toFun x))) i
          have hxr : xr = @cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod ((r.toFun x.1).1 i) :=
            Subtype.ext xr.2.symm
          change twistRowEnt (rX_to_R.toFun (rX.toFun (HQ.toLinearMap x).1 - vX)) i + (c₂.toFun xr).1 =
            twistRowEnt (r₁_to_R.toFun (r₁.toFun (HQ.toLinearMap x).1 - v1)) i
          rw [rX_to_R.toFun.map_sub, r₁_to_R.toFun.map_sub]
          change (twistRowEnt (rX_to_R.toFun (rX.toFun (HQ.toLinearMap x).1)) i - sX) + (c₂.toFun xr).1 =
            twistRowEnt (r₁_to_R.toFun (r₁.toFun (HQ.toLinearMap x).1)) i - s1
          have hsX : sX =
              (HX.toLinearMap (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod ((rX.toFun x.1).1 i))).1 := hηX
          have hs1 : s1 =
              (H₁.toLinearMap (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod ((r₁.toFun x.1).1 i))).1 := hη1
          rw [h1, h2, hsX, hs1, hxr, show (rX.toFun x.1).1 i = (r.toFun x.1).1 i from hrX_ent,
            show (r₁.toFun x.1).1 i = (r.toFun x.1).1 i from hr1_ent]
          change (_ - ((H₁.toLinearMap _).1 - (-c₂.toFun _).1)) + _ = _
          rw [show (-(c₂.toFun (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod ((r.toFun x.1).1 i)))).1 =
            -(c₂.toFun (@cut4Map R _ 8 n₂ QU Q₂ _ _ _ D₂ _ isPin₂ P₁U P₂ Xmod ((r.toFun x.1).1 i))).1 from
            rfl]
          abel)))
      rw [hdiff, Functor.map_sub, sub_eq_zero]
      dsimp only at hu
      have hrc₂ := congrArg (rHomD P₀).map hc₂
      rw [Functor.map_comp, Functor.map_comp, hu] at hrc₂
      have hnat_c₂ := twistRowDerivedIso_natural T₀ SuccIdx.wt hT₀_wt ρ₀ c₂
      have hrow_c₂ : (toD' (p1LocV R false)).map (twistRowMap T₀ ρ₀ c₂) =
          (toD' (p1LocV R false)).map (twistRowShiftIso T₀ _ ρ₀ 1).hom ≫
            inv ((toD' (p1LocV R false)).map (shiftMap (r₄ ≫ iR₄.hom) 1)) ≫
            (toD' (p1LocV R false)).map (obs₂ ≫ tensorCornerMap P₁V.forget _ _ _ _ r₁_to_R ≫ iR₅.hom) := by
        calc (toD' (p1LocV R false)).map (twistRowMap T₀ ρ₀ c₂)
            = (twistRowDerivedIso T₀ _ SuccIdx.wt hT₀_wt ρ₀).hom ≫
                (rHomD P₀).map ((toD' (p1LocU R false)).map c₂) ≫
                (twistRowDerivedIso T₀ _ SuccIdx.wt hT₀_wt ρ₀).inv := by
              rw [← Category.assoc, show (rHomD P₀).map ((toD' (p1LocU R false)).map c₂) =
                (rHomD (TwistEnd.bimodule T₀ ρ₀)).map ((toD' (p1LocU R false)).map c₂) from rfl,
                ← hnat_c₂, Category.assoc, Iso.hom_inv_id, Category.comp_id]
          _ = _ := by
              rw [hrc₂]
              dsimp only [target]
              simp only [Category.assoc, ← Functor.map_comp, ← (toD' (p1LocU R false)).map_comp,
                Iso.inv_hom_id, (toD' (p1LocU R false)).map_id, Functor.map_id, Category.id_comp,
                Iso.hom_inv_id_assoc]
              rw [← Functor.map_comp_assoc, ← (toD' (p1LocU R false)).map_comp]
              erw [show (show (tensorCornerMod fgU (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) Xmod).shift 1 ⟶
                    restrictScalars (p1LocForgetU R) (X₄₁.shift 1) from shiftMap eX₄.inv 1) ≫
                  (show restrictScalars (p1LocForgetU R) (X₄₁.shift 1) ⟶
                    (tensorCornerMod fgU (P₂.idem P₂.v₄) (P₂.idem_mem P₂.v₄) (P₂.idem_idem P₂.v₄) (P₂.idem_d P₂.v₄) Xmod).shift 1 from shiftMap eX₄.hom 1) =
                  𝟙 _ from DifferentialGradedModule.Hom.ext (LinearMap.ext fun _ ↦ rfl)]
              rw [(toD' (p1LocU R false)).map_id, (rHomD P₀).map_id, Category.id_comp, Iso.hom_inv_id_assoc,
                (rHomD P₀).map_id]
              dsimp only [fgU, P₀]
              erw [Category.id_comp, Iso.hom_inv_id, Category.comp_id]
      rw [(toD' (p1LocV R false)).map_comp (shiftMap (r₄ ≫ iR₄.hom) 1),
        (toD' (p1LocV R false)).map_comp (twistRowShiftIso T₀ _ ρ₀ 1).inv, hrow_c₂,
        ← Category.assoc ((toD' (p1LocV R false)).map (twistRowShiftIso T₀ _ ρ₀ 1).inv),
        ← (toD' (p1LocV R false)).map_comp, Iso.inv_hom_id, (toD' (p1LocV R false)).map_id,
        Category.id_comp, IsIso.hom_inv_id_assoc]
    obtain ⟨eYQ_X⟩ := @extendByPin_iso_of_strict_qi R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂
      (p1DrinV_pinFree R) hpf₂ wtV wt₂ hwV hw₂ P₁V P₂ Qmod YQ (twistRowMod T₁ UX ρ₁)
      (@extendByPin_restrictA_iso R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod HQ)
      rX hrX_iso HQ
      (@extendByPin_eta_act R _ 8 n₂ QV Q₂ _ _ _ D₂ _ isPin₂ (p1DrinV_pinFree R) hpf₂ P₁V P₂ Qmod HQ)
      hobsX_0
    exact ⟨UX, ⟨eYQ_Y.symm ≪≫ eYQ_X⟩⟩
  obtain ⟨U, ⟨eYU⟩⟩ := hlift
  let eU_iso : (toD' SV).obj Y ≅ (rHomD P₁).obj ((toD' SU).obj U) :=
    eYU ≪≫ twistRowDerivedIso T₁ U SuccIdx.wt hT₁_wt ρ₁
  have hrt := (adjD P₁).right_triangle_components ((toD' SU).obj U)
  haveI : IsIso ((adjD P₁).unit.app ((rHomD P₁).obj ((toD' SU).obj U)) ≫
      (rHomD P₁).map ((adjD P₁).counit.app ((toD' SU).obj U))) := by
    rw [hrt]; exact IsIso.id _
  haveI : IsIso ((adjD P₁).unit.app ((rHomD P₁).obj ((toD' SU).obj U))) :=
    IsIso.of_isIso_comp_right ((adjD P₁).unit.app ((rHomD P₁).obj ((toD' SU).obj U)))
      ((rHomD P₁).map ((adjD P₁).counit.app ((toD' SU).obj U)))
  have hnat := (adjD P₁).unit.naturality eU_iso.hom
  haveI : IsIso ((adjD P₁).unit.app ((toD' SV).obj Y) ≫
      (derivedTensorFunctor P₁ ⋙ rHomD P₁).map eU_iso.hom) := by
    rw [show (adjD P₁).unit.app ((toD' SV).obj Y) ≫ (derivedTensorFunctor P₁ ⋙ rHomD P₁).map eU_iso.hom =
      eU_iso.hom ≫ (adjD P₁).unit.app ((rHomD P₁).obj ((toD' SU).obj U)) from hnat.symm]
    infer_instance
  exact IsIso.of_isIso_comp_right ((adjD P₁).unit.app ((toD' SV).obj Y))
    ((derivedTensorFunctor P₁ ⋙ rHomD P₁).map eU_iso.hom)

end EssSurj

end IntegralARC.PuncturedSquare
