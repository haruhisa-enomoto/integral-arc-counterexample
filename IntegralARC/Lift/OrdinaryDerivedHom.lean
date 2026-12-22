module

public import StacksFrontier.Algebra.DifferentialGraded.Module.GradedSubmodule
public import StacksFrontier.Algebra.DifferentialGraded.Module.CharacterDualExact
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryHom
public import StacksFrontier.Algebra.DifferentialGraded.Module.CanonicalDeltaFunctorStacksSign
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryProducts
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-! # Maps between degree-zero modules over a nonpositive DG algebra -/

@[expose] public noncomputable section

namespace IntegralARC
open CategoryTheory DifferentialGradedModule
universe u
variable {k : Type u} [CommRing k] {A : DifferentialGradedAlgebra.{u,u} k}

/-- Strict nonpositivity of the graded algebra on which the DG truncation is performed. -/
def StrictlyNonpositive (A : DifferentialGradedAlgebra.{u,u} k) : Prop :=
  ∀ (n : ℤ), 0 < n → ∀ b ∈ A.grading n, b = 0

namespace UpperTruncation
variable (M : DifferentialGradedModule.{u,u,u} A) (a : ℤ)

/-- Below a take the full graded piece, in degree a take the cycles, and above a take zero. -/
def piece (n : ℤ) : Submodule k M.M where
  carrier := {x | x ∈ M.grading n ∧ (a < n → x = 0) ∧ (n = a → M.d x = 0)}
  zero_mem' := ⟨(M.grading n).zero_mem,fun _ ↦ rfl,fun _ ↦ M.d.map_zero⟩
  add_mem' := fun ⟨hx,hb,hd⟩ ⟨hy,hc,he⟩ ↦ ⟨(M.grading n).add_mem hx hy,
    fun h ↦ by rw [hb h,hc h,zero_add],fun h ↦ by rw [map_add,hd h,he h,zero_add]⟩
  smul_mem' := fun r _ ⟨hx,hb,hd⟩ ↦ ⟨(M.grading n).smul_mem r hx,
    fun h ↦ by rw [hb h,smul_zero],fun h ↦ by rw [map_smul,hd h,smul_zero]⟩

def total := ⨆ n, piece M a n

theorem into_total {n : ℤ} {x : M.M} (hx : x ∈ piece M a n) : x ∈ total M a := le_iSup (piece M a) n hx

theorem component_mem (n : ℤ) {x : M.M} (hx : x ∈ total M a) :
    (DirectSum.decompose M.grading x n : M.M) ∈ piece M a n := by
  refine Submodule.iSup_induction (piece M a) (motive := fun z ↦ (DirectSum.decompose M.grading z n : M.M) ∈ piece M a n) hx ?_ ?_ ?_
  · intro i x hx
    by_cases hi : i = n
    · subst i
      rwa [DirectSum.decompose_of_mem_same M.grading hx.1]
    · rw [DirectSum.decompose_of_mem_ne M.grading hx.1 hi]
      exact (piece M a n).zero_mem
  · simp
  · intro x y hx hy
    simpa only [DirectSum.decompose_add,DirectSum.add_apply,Submodule.coe_add] using (piece M a n).add_mem hx hy

theorem piece_d {n : ℤ} {x : M.M} (hx : x ∈ piece M a n) : M.d x ∈ piece M a (n+1) := by
  refine ⟨M.d_mem n x hx.1,?_,fun _ ↦ DFunLike.congr_fun M.d_comp_d x⟩
  intro h
  by_cases he : n=a
  · exact hx.2.2 he
  · rw [hx.2.1 (by omega),map_zero]

theorem piece_smul (hA : StrictlyNonpositive A) {n m : ℤ} {x : M.M} (hx : x ∈ piece M a n)
    (b : A.grading m) : MulOpposite.op (b : A.A) • x ∈ piece M a (n+m) := by
  by_cases hm : 0 < m
  · rw [hA m hm b b.property,MulOpposite.op_zero,zero_smul]
    exact (piece M a _).zero_mem
  by_cases hn : a < n
  · rw [hx.2.1 hn,smul_zero]
    exact (piece M a _).zero_mem
  refine ⟨M.smul_mem n m x b hx.1 b.property,fun h ↦ by omega,?_⟩
  intro h
  have he : n = a := by omega
  have hm' : m = 0 := by omega
  have hd := hA (m+1) (by omega) (A.d b) (A.d_mem m b b.property)
  rw [M.leibniz n m x b hx.1 b.property,hx.2.2 he,hd]
  simp

/-- Cutting a DG module at a preserves the action because positive algebra components vanish. -/
def sub (hA : StrictlyNonpositive A) : GradedSub M where
  carrier := {
    carrier := total M a
    zero_mem' := (total M a).zero_mem
    add_mem' := (total M a).add_mem
    smul_mem' := by
      intro b x hx
      refine Submodule.iSup_induction (piece M a) (motive := fun z ↦ b • z ∈ total M a) hx ?_ ?_ ?_
      · intro n x hx
        obtain ⟨b,rfl⟩ := MulOpposite.op_surjective b
        induction b using DirectSum.Decomposition.inductionOn A.grading with
        | zero => simp
        | add b c hb hc => simpa only [MulOpposite.op_add,add_smul] using (total M a).add_mem hb hc
        | @homogeneous m b => exact into_total M a (piece_smul M a hA hx b)
      · simp
      · intro x y hx hy
        simpa only [smul_add] using (total M a).add_mem hx hy }
  decompose_mem := fun n _ hx ↦ into_total M a (component_mem M a n hx)
  d_mem := by
    intro x hx
    change M.d x ∈ total M a
    change x ∈ total M a at hx
    refine Submodule.iSup_induction (piece M a) (motive := fun z ↦ M.d z ∈ total M a) hx ?_ ?_ ?_
    · intro n x hx
      exact into_total M a (piece_d M a hx)
    · simp
    · intro x y hx hy
      simpa only [map_add] using (total M a).add_mem hx hy

theorem homogeneous_mem {n : ℤ} {x : M.M} (hx : x ∈ M.grading n) :
    x ∈ total M a ↔ x ∈ piece M a n := by
  refine ⟨fun h ↦ ?_,into_total M a⟩
  simpa only [DirectSum.decompose_of_mem_same M.grading hx] using component_mem M a n h

end UpperTruncation
end IntegralARC

namespace IntegralARC.UpperTruncation
open CategoryTheory CategoryTheory.Limits DifferentialGradedModule
universe u
variable {k : Type u} [CommRing k] {A : DifferentialGradedAlgebra.{u,u} k}
variable (M : DifferentialGradedModule.{u,u,u} A) (a : ℤ) (hA : StrictlyNonpositive A)
local notation "U" => sub M a hA
local notation "π" => CategoryTheory.Functor.map (forgetToCochainComplex A) (GradedSub.ι (sub M a hA))

theorem strict_bound : (U).obj.toCochainComplex.IsStrictlyLE a := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply subsingleton_of_forall_eq 0
  intro z
  let x : (U).obj.grading i := z
  have hx : x.val.val ∈ piece M a i := (homogeneous_mem M a x.property).mp x.val.property
  exact Subtype.ext (Subtype.ext (hx.2.1 hi))

/-- A map from a strictly bounded-above complex lands at its top degree in cycles. -/
theorem image_mem {K : CochainComplex (ModuleCat.{u} k) ℤ} [K.IsStrictlyLE a]
    (f : K ⟶ M.toCochainComplex) (n : ℤ) (x : K.X n) : ((f.f n).hom x : M.grading n).val ∈ total M a := by
  apply into_total M a (n := n)
  refine ⟨((f.f n).hom x).property,?_,?_⟩
  · intro h
    have hh : f.f n = 0 := (K.isZero_of_isStrictlyLE a n h).eq_of_src _ _
    rw [hh]
    rfl
  · rintro rfl
    have hh : K.d n (n+1) = 0 := (K.isZero_of_isStrictlyLE n (n+1) (by omega)).eq_of_tgt _ _
    have h := f.comm n (n+1)
    rw [hh,zero_comp] at h
    have v := ConcreteCategory.congr_hom h x
    change ((M.toCochainComplex.d n (n+1)).hom ((f.f n).hom x)) = 0 at v
    have hd : ((M.toCochainComplex.d n (n+1)).hom ((f.f n).hom x) : M.grading (n+1)).val =
        M.d (((f.f n).hom x : M.grading n).val) := by rw [toCochainComplex_d]; rfl
    exact hd.symm.trans (congrArg Subtype.val v)

def factorPiece {K : CochainComplex (ModuleCat.{u} k) ℤ} [K.IsStrictlyLE a] (f : K ⟶ M.toCochainComplex)
    (n : ℤ) : K.X n ⟶ (U).obj.toCochainComplex.X n :=
  ModuleCat.ofHom {
    toFun x := (⟨⟨((f.f n).hom x : M.grading n).val,image_mem M a f n x⟩,((f.f n).hom x).property⟩ : (U).obj.grading n)
    map_add' x y := Subtype.ext (Subtype.ext (congrArg (fun z : M.grading n ↦ (z : M.M)) ((f.f n).hom.map_add x y)))
    map_smul' r x := Subtype.ext (Subtype.ext (congrArg (fun z : M.grading n ↦ (z : M.M)) ((f.f n).hom.map_smul r x))) }

theorem incl_mono_at (n : ℤ) : Mono ((π).f n) :=
  (ModuleCat.mono_iff_injective _).mpr (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : M.grading n ↦ (z : M.M)) h)))

theorem factorPiece_fac {K : CochainComplex (ModuleCat.{u} k) ℤ} [K.IsStrictlyLE a] (f : K ⟶ M.toCochainComplex)
    (n : ℤ) : factorPiece M a hA f n ≫ (π).f n = f.f n := rfl

def factor {K : CochainComplex (ModuleCat.{u} k) ℤ} [K.IsStrictlyLE a] (f : K ⟶ M.toCochainComplex) :
    K ⟶ (U).obj.toCochainComplex where
  f := factorPiece M a hA f
  comm' p q _ := by
    let := incl_mono_at M a hA q
    apply (cancel_mono ((π).f q)).mp
    erw [Category.assoc,← (π).comm,← Category.assoc,factorPiece_fac,Category.assoc,factorPiece_fac,f.comm]

theorem factor_fac {K : CochainComplex (ModuleCat.{u} k) ℤ} [K.IsStrictlyLE a] (f : K ⟶ M.toCochainComplex) :
    factor M a hA f ≫ π = f := by ext n : 1; exact factorPiece_fac M a hA f n

/-- Forgetting the action identifies DG truncation with Mathlib's good upper truncation,
compatibly with both inclusions into the original complex. -/
def comparison : {e : (U).obj.toCochainComplex ≅ M.toCochainComplex.truncLE a // e.hom ≫ M.toCochainComplex.ιTruncLE a = π} := by
  let K := M.toCochainComplex
  let T := (U).obj.toCochainComplex
  let : T.IsStrictlyLE a := strict_bound M a hA
  let v : T ⟶ K.truncLE a := inv (T.ιTruncLE a) ≫ CochainComplex.truncLEMap π a
  let w : K.truncLE a ⟶ T := factor M a hA (K.ιTruncLE a)
  have hv : v ≫ K.ιTruncLE a = π := by
    dsimp only [v]
    erw [Category.assoc,CochainComplex.ιTruncLE_naturality,IsIso.inv_hom_id_assoc]
  have hw : w ≫ π = K.ιTruncLE a := factor_fac M a hA _
  have hm (i : ℤ) := incl_mono_at M a hA i
  let : Mono π := HomologicalComplex.mono_of_mono_f π hm
  let : Mono (K.ιTruncLE a) := (inferInstance : Mono (HomologicalComplex.ιTruncLE K (ComplexShape.embeddingUpIntLE a)))
  refine ⟨⟨v,w,?_,?_⟩,hv⟩
  · apply (cancel_mono π).mp
    rw [Category.assoc,hw,hv,Category.id_comp]
  · apply (cancel_mono (K.ιTruncLE a)).mp
    rw [Category.assoc,hv,hw,Category.id_comp]

end IntegralARC.UpperTruncation

namespace IntegralARC.UpperTruncation
open CategoryTheory CategoryTheory.Limits DifferentialGradedModule
universe u
variable {k : Type u} [CommRing k] {A : DifferentialGradedAlgebra.{u,u} k}
variable {M N : DifferentialGradedModule.{u,u,u} A} (a : ℤ) (hA : StrictlyNonpositive A)

theorem incl_quasiIsoAt (M : DifferentialGradedModule.{u,u,u} A) (i : ℤ) (hi : i ≤ a) :
    QuasiIsoAt ((forgetToCochainComplex A).map (sub M a hA).ι) i := by
  let e := comparison M a hA
  have := CochainComplex.quasiIsoAt_ιTruncLE M.toCochainComplex a i hi
  rw [← e.property]
  exact quasiIsoAt_comp e.val.hom (M.toCochainComplex.ιTruncLE a) i

theorem incl_quasiIso (M : DifferentialGradedModule.{u,u,u} A) (hu : M.toCochainComplex.IsLE a) :
    QuasiIso ((forgetToCochainComplex A).map (sub M a hA).ι) := by
  let e := comparison M a hA
  rw [← e.property]
  exact quasiIso_comp e.val.hom (M.toCochainComplex.ιTruncLE a)


end IntegralARC.UpperTruncation

namespace IntegralARC.Lift
open CategoryTheory DifferentialGradedModule
universe u
set_option quotPrecheck false
variable {k : Type u} [Field k] {A : DifferentialGradedAlgebra.{u,u} k}
  {P M N : DifferentialGradedModule.{u,u,u} A}
local notation "L" => toDerivedCategory' A

/-- A module supported in degree zero. -/
def SupportedAtZero (M : DifferentialGradedModule.{u,u,u} A) := ∀ x : M.M, x ∈ M.grading 0

theorem SupportedAtZero.off (h : SupportedAtZero M) {n : ℤ} (hn : n ≠ 0) {x : M.M} (hx : x ∈ M.grading n) :
    x = 0 := by
  classical
  rw [← DirectSum.gradedProjection_of_mem_same M.grading (h x),DirectSum.gradedProjection_of_mem_ne M.grading hx hn]

theorem SupportedAtZero.closed (h : SupportedAtZero M) (x : M.M) : M.d x = 0 :=
  h.off (by decide : (0+1 : ℤ) ≠ 0) (M.d_mem 0 x (h x))

theorem SupportedAtZero.strictLE (h : SupportedAtZero M) : M.toCochainComplex.IsStrictlyLE 0 := by
  apply (CochainComplex.isStrictlyLE_iff _ _).mpr
  intro n hn
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact subsingleton_of_forall_eq 0 fun (x : M.grading n) ↦ Subtype.ext (h.off (by omega) x.property)

theorem SupportedAtZero.map_project (h : SupportedAtZero M) (s : P ⟶ M) (x : P.M) :
    s.toFun (DirectSum.gradedProjection P.grading 0 x) = s.toFun x := by
  rw [DifferentialGraded.LeftModule.gradedProjection_comm P.grading M.grading s.toFun s.map_grading,
    DirectSum.gradedProjection_of_mem_same M.grading (h _)]

private theorem lift_closed (s : P ⟶ M) (hs : IsQuasiIsomorphism s) (hM : SupportedAtZero M) (x : M.M) :
    ∃ v : P.M, P.d v = 0 ∧ s.toFun v = x := by
  obtain ⟨v,_,hv,w,_,hw⟩ := (hs 0).1 x (hM x) (hM.closed x)
  exact ⟨v,hv,(sub_eq_zero.mp ((hM.closed w).symm.trans hw).symm).symm⟩

/-- A quasi-isomorphism from a module with closed degree-zero part onto an ordinary module
has the same maps to any ordinary target as its quotient in degree zero. -/
theorem factor_ordinary (s : P ⟶ M) (g : P ⟶ N) (hs : IsQuasiIsomorphism s)
    (hp : ∀ x ∈ P.grading 0, P.d x = 0) (hM : SupportedAtZero M) (hN : SupportedAtZero N) :
    ∃ t : M ⟶ N, s ≫ t = g := by
  classical
  have surj : Function.Surjective s.toFun := fun x ↦ by
    obtain ⟨v,_,hv⟩ := lift_closed s hs hM x
    exact ⟨v,hv⟩
  have ker (x : P.M) (hx : s.toFun x = 0) : g.toFun x = 0 := by
    let v := DirectSum.gradedProjection P.grading 0 x
    have hv : v ∈ P.grading 0 := DirectSum.gradedProjection_mem ..
    obtain ⟨w,_,hw⟩ := (hs 0).2 v hv (hp v hv) ⟨0,zero_mem _,by rw [map_zero,hM.map_project,hx]⟩
    rw [← hN.map_project g x]
    change g.toFun v = 0
    rw [← hw]
    exact (LinearMap.congr_fun g.map_d w).trans (hN.closed _)
  obtain ⟨r,hr⟩ := s.toFun.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
  let t := g.toFun ∘ₗ r
  have fac (x : P.M) : t (s.toFun x) = g.toFun x := by
    apply sub_eq_zero.mp
    change g.toFun (r (s.toFun x)) - g.toFun x = 0
    rw [← map_sub]
    exact ker _ ((map_sub s.toFun _ _).trans (sub_eq_zero.mpr (LinearMap.congr_fun hr (s.toFun x))))
  refine ⟨{ toFun := t
            map_smul := ?_
            map_grading := ?_
            map_d := LinearMap.ext (fun x ↦ by change t (M.d x) = N.d (t x); rw [hM.closed,hN.closed,map_zero]) },
    Hom.ext (LinearMap.ext fac)⟩
  · intro x a
    obtain ⟨v,rfl⟩ := surj x
    rw [← s.map_smul,fac,fac,g.map_smul]
  · intro n x hx
    by_cases hn : n = 0
    · subst n; exact hN _
    · rw [hM.off hn hx,map_zero]; exact zero_mem _

/-- In degree zero, passing from ordinary modules to the unbounded derived category
preserves the entire Hom set. -/
theorem ordinary_localization_bijective (hA : StrictlyNonpositive A) (hM : SupportedAtZero M) (hN : SupportedAtZero N) :
    Function.Bijective ((L).map : (M ⟶ N) → _) := by
  classical
  obtain ⟨P, s, hq, ⟨hp⟩⟩ := exists_propertyP_resolution A M
  have hs := isQuasiIsomorphism_of_quasiIso s hq
  have si : IsIso ((L).map s) := isIso_q_map_toHomotopyCategory_map s hq
  let H := toHomotopyCategory A
  have hb := bijective_q_map_of_propertyP (Nonempty.intro hp) N
  constructor
  · intro f g hfg
    have e : (L).map (s ≫ f) = (L).map (s ≫ g) := by simp only [Functor.map_comp,hfg]
    obtain ⟨t⟩ := (Quotient.functor_map_eq_iff (homotopyRel A) _ _).mp (hb.injective e)
    apply Hom.ext; apply LinearMap.ext; intro x
    obtain ⟨v,hv,rfl⟩ := lift_closed s hs hM x
    change (s ≫ f).toFun v = (s ≫ g).toFun v
    exact sub_eq_zero.mp (by simpa only [hN.closed,hv,map_zero,zero_add] using t.homotopy_eq v)
  · intro f
    obtain ⟨q,hq⟩ := hb.surjective ((L).map s ≫ f)
    obtain ⟨g,rfl⟩ := H.map_surjective q
    let u := (UpperTruncation.sub P 0 hA).ι
    have := hM.strictLE
    have hp : P.toCochainComplex.IsLE 0 := (CochainComplex.isLE_iff _ _).mpr fun i hi ↦
      (exactAt_iff_of_quasiIsoAt ((forgetToCochainComplex A).map s) i).mpr (M.toCochainComplex.exactAt_of_isLE 0 i hi)
    have hu := UpperTruncation.incl_quasiIso 0 hA P hp
    have ui : IsIso ((L).map u) := isIso_q_map_toHomotopyCategory_map u hu
    have hus : QuasiIso ((forgetToCochainComplex A).map (u ≫ s)) := by rw [Functor.map_comp]; infer_instance
    obtain ⟨t,ht⟩ := factor_ordinary (u ≫ s) (u ≫ g) (isQuasiIsomorphism_of_quasiIso _ hus)
      (fun x hx ↦ Subtype.ext (((UpperTruncation.homogeneous_mem P 0 hx).mp x.property).2.2 rfl)) hM hN
    refine ⟨t,(cancel_epi ((L).map s)).mp ((cancel_epi ((L).map u)).mp ?_)⟩
    change (L).map g = (L).map s ≫ f at hq
    rw [← hq,← Category.assoc,← (L).map_comp,← (L).map_comp,ht,(L).map_comp]

/-- The nonpositive truncation of a resolution of an ordinary source has
no maps to a module supported in strictly positive degrees. -/
theorem derivedHom_subsingleton_of_supportedAtZero_of_positive
    (hA : StrictlyNonpositive A) (hM : SupportedAtZero M)
    (hN : ∀ i : ℤ, i ≤ 0 → N.grading i = ⊥) :
    Subsingleton ((L).obj M ⟶ (L).obj N) := by
  obtain ⟨P, s, hq, ⟨hp⟩⟩ := exists_propertyP_resolution A M
  have : IsIso ((L).map s) := isIso_q_map_toHomotopyCategory_map s hq
  have := hM.strictLE
  have hP : P.toCochainComplex.IsLE 0 :=
    (CochainComplex.isLE_iff _ _).mpr fun i hi ↦
      (exactAt_iff_of_quasiIsoAt ((forgetToCochainComplex A).map s) i).mpr
        (M.toCochainComplex.exactAt_of_isLE 0 i hi)
  let t := UpperTruncation.sub P 0 hA
  have hu := UpperTruncation.incl_quasiIso 0 hA P hP
  have : IsIso ((L).map t.ι) := isIso_q_map_toHomotopyCategory_map t.ι hu
  apply subsingleton_of_forall_eq 0
  intro f
  obtain ⟨g, hg⟩ := (bijective_q_map_of_propertyP ⟨hp⟩ N).2 ((L).map s ≫ f)
  obtain ⟨g, rfl⟩ := (toHomotopyCategory A).map_surjective g
  have hz : t.ι ≫ g = 0 := by
    apply Hom.ext
    apply LinearMap.ext
    intro x
    induction x using DirectSum.Decomposition.inductionOn t.obj.grading with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | @homogeneous i x =>
      by_cases hi : i ≤ 0
      · have hm := (t.ι ≫ g).map_grading i _ x.2
        rw [hN i hi, Submodule.mem_bot] at hm
        exact hm
      · have hpiece := (UpperTruncation.homogeneous_mem P 0 x.2).mp x.1.property
        have hzero : x.val = 0 := Subtype.ext (hpiece.2.1 (by omega))
        exact (congrArg (t.ι ≫ g).toFun hzero).trans (map_zero _)
  change (L).map g = (L).map s ≫ f at hg
  apply (cancel_epi ((L).map s)).mp
  apply (cancel_epi ((L).map t.ι)).mp
  rw [← hg, ← (L).map_comp, hz, Functor.map_zero]
  simp

end IntegralARC.Lift
