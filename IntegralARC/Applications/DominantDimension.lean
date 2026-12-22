module

public import IntegralARC.Applications.SymmetricDuality
public import Mathlib.RingTheory.Finiteness.Prod

/-! # Endomorphism rings of self-orthogonal generators

Over a finite-dimensional symmetric algebra `A`, every finite module embeds in
a finite free module. The cokernel stays in the positive right orthogonal of
`V = A × L` if the original module was there. Apply the corner right adjoint
to these short exact sequences to obtain a projective-injective coresolution
of `B = End_A(V)ᵒᵖ`. The Ext assertion uses the same adjunction and `e(DB) ≃ V`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Applications

open CategoryTheory CategoryTheory.Abelian
open IntegralARC.Endomorphism

universe u

/-- Splice short exact sequences from a family closed under taking the indicated
cosyzygies. Only the starting object needs to be identified with the regular module. -/
theorem dominantDimension_of_steps {B : Type u} [Ring B] {ι : Type*}
    (C : ι → ModuleCat.{u} B) (i₀ : ι) (e : B ≃ₗ[B] C i₀)
    (step : ∀ i, ∃ (j : ι) (J : ModuleCat.{u} B) (f : C i ⟶ J) (g : J ⟶ C j),
      Module.Finite B J ∧ Module.Projective B J ∧ Module.Injective B J ∧
      Function.Injective f.hom ∧ Function.Surjective g.hom ∧ Function.Exact f.hom g.hom) :
    HasInfiniteDominantDimension B := by
  choose next J f g hfin hproj hinj hf hg hex using step
  let a : ℕ → ι := Nat.rec i₀ (fun _ ↦ next)
  refine ⟨fun n ↦ J (a n), (f i₀).hom.comp e.toLinearMap,
    fun n ↦ (f (next (a n))).hom.comp (g (a n)).hom,
    fun n ↦ ⟨hfin _, hproj _, hinj _⟩, (hf i₀).comp e.injective, ?_, fun n ↦ ?_⟩
  · exact (hf (next i₀)).comp_exact_iff_exact.mpr (e.surjective.comp_exact_iff_exact.mpr (hex i₀))
  · exact (hg (a n)).comp_exact_iff_exact.mpr
      ((hf (next (next (a n)))).comp_exact_iff_exact.mpr (hex (next (a n))))

variable {k A : Type u} [Field k] [Ring A] [Algebra k A] [FiniteDimensional k A]
  (tr : A →ₗ[k] k) (hsym : ∀ x y : A, tr (x * y) = tr (y * x))
  (hbij : Function.Bijective (fun x : A ↦ tr.comp (LinearMap.mulLeft k x)))

include hsym hbij in
/-- The dual basis separates points and every linear form lifts through the trace. -/
lemma exists_inj_fin_pi_of_symmetric (W : Type u) [AddCommGroup W] [Module A W]
    [Module.Finite A W] : ∃ (r : ℕ) (ι : W →ₗ[A] (Fin r → A)), Function.Injective ι := by
  let _ : Module k W := Module.compHom W (algebraMap k A)
  let _ : IsScalarTower k A W := ⟨fun c a x ↦ by rw [Algebra.smul_def, mul_smul]; rfl⟩
  have := Module.Finite.trans A W (R := k)
  let b := Module.finBasis k W
  let t := traceHomEquiv tr hsym hbij W
  refine ⟨Module.finrank k W, LinearMap.pi (fun i ↦ t.symm (b.dualBasis i)), fun x y h ↦ ?_⟩
  apply b.repr.injective
  ext i
  have hi : t (t.symm (b.dualBasis i)) x = t (t.symm (b.dualBasis i)) y :=
    congrArg tr (congrFun h i)
  rw [t.apply_symm_apply] at hi
  simpa [Module.Basis.dualBasis_apply] using hi

variable {L : Type u} [AddCommGroup L] [Module A L]

local notation "B" => EndOp A L
local notation "V" => A × L
local notation "F" => CornerE.coind A L

/-- Coinduction takes a finite free module to a finite projective, since
`A` is a direct summand of `V` and `F(V) ≃ B`. -/
lemma coind_free (r : ℕ) :
    Module.Finite B ((F).obj (ModuleCat.of A (Fin r → A))) ∧
    Module.Projective B ((F).obj (ModuleCat.of A (Fin r → A))) := by
  let i := EndOpHomMod.map (L := L) (LinearMap.inl A A L)
  let p := EndOpHomMod.map (L := L) (LinearMap.fst A A L)
  let e := (EndOpHomMod.regularEquiv (A := A) (L := L)).symm
  have := Module.Projective.of_equiv e
  have := Module.Finite.equiv e
  have := Module.Projective.of_split i p rfl
  have := Module.Finite.of_surjective p fun x ↦ ⟨i x, rfl⟩
  let u := (EndOpHomMod.piEquiv (A := A) (L := L) (X := A) r).symm
  exact ⟨Module.Finite.equiv u, Module.Projective.of_equiv u⟩

include hsym hbij in
/-- An injective endomorphism ring would make its generator injective, hence
a summand of a finite free module. -/
lemma not_injective_endOp [Module.Finite A L] (hnp : ¬ Module.Projective A L) :
    ¬ Module.Injective B B := by
  intro hB
  have hF := CornerE.fullyFaithful A L
  have := hF.full
  have := hF.faithful
  have hFV : Injective ((F).obj (ModuleCat.of A V)) :=
    Injective.of_iso EndOpHomMod.regularEquiv.symm.toModuleIso
      (Module.injective_object_of_injective_module B B)
  have hV : Module.Injective A V := (Module.injective_iff_injective_object A V).mpr
    ((CornerE.adj A L).injective_of_map_injective _ hFV)
  obtain ⟨r, i, hi⟩ := exists_inj_fin_pi_of_symmetric tr hsym hbij V
  obtain ⟨p, hp⟩ := hV.out i hi LinearMap.id
  have := Module.Projective.of_split i p (LinearMap.ext hp)
  exact hnp (Module.Projective.of_split (LinearMap.inr A A L) (LinearMap.snd A A L) rfl)

include hsym hbij in
/-- Coinduce the successive embeddings into finite free modules. -/
lemma dominantDimension_endOp [Module.Finite A L]
    (hV : ∀ n, Subsingleton (Ext (ModuleCat.of A V) (ModuleCat.of A V) (n + 1))) :
    HasInfiniteDominantDimension B := by
  let ι := {Y : ModuleCat.{u} A // Module.Finite A Y ∧
    ∀ n, Subsingleton (Ext (ModuleCat.of A V) Y (n + 1))}
  let i₀ : ι := ⟨ModuleCat.of A V, inferInstanceAs (Module.Finite A V), hV⟩
  refine dominantDimension_of_steps (fun i : ι ↦ (F).obj i.1) i₀
    EndOpHomMod.regularEquiv.symm (fun i ↦ ?_)
  have := i.2.1
  obtain ⟨r, f, hf⟩ := exists_inj_fin_pi_of_symmetric tr hsym hbij i.1
  let P := Fin r → A
  let g := (LinearMap.range f).mkQ
  let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
    (ModuleCat.hom_ext (LinearMap.ext fun y ↦ (Submodule.Quotient.mk_eq_zero _).mpr ⟨y, rfl⟩))
  have hS : S.ShortExact := shortExact_of_injective_surjective_exact S hf
    (Submodule.mkQ_surjective _) (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mp hx)
  have := selfInjective_of_trace tr hsym hbij
  have : Injective S.X₂ := Module.injective_object_of_injective_module A P
  let j : ι := ⟨S.X₃, Module.Finite.of_surjective g (Submodule.mkQ_surjective _),
    ext_cosyzygy hS i.2.2⟩
  have h := CornerE.coind_shortExact hS (i.2.2 0)
  have hp := coind_free (A := A) (L := L) r
  exact ⟨j, (F).obj S.X₂, (F).map S.f, (F).map S.g, hp.1, hp.2,
    (Module.injective_iff_injective_object B _).mpr (Functor.injective_obj F S.X₂),
    h.moduleCat_injective_f, h.moduleCat_surjective_g,
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h.exact⟩

include hsym hbij in
/-- **Proposition 6.3**. The three consequences of self-orthogonality for the
endomorphism ring of a generator over a symmetric algebra. -/
theorem tachikawaOne_of_symmetric_selfOrthogonal
    [Module k L] [IsScalarTower k A L] [FiniteDimensional k L]
    (hnp : ¬ Module.Projective A L)
    (hself : ∀ n : ℕ, Subsingleton (Ext (ModuleCat.of A L) (ModuleCat.of A L) (n + 1))) :
    ¬ Module.Injective B B ∧ HasInfiniteDominantDimension B ∧
      ∀ n : ℕ, Subsingleton (Ext (ModuleCat.of B (DualRegular k B)) (ModuleCat.of B B) (n + 1)) := by
  have := Module.Finite.of_restrictScalars_finite k A L
  have := Module.injective_object_of_injective_module A A (inj := selfInjective_of_trace tr hsym hbij)
  have hV := fun n ↦ ext_prod_subsingleton n (hself n)
    (Ext.subsingleton_of_injective _ _ n)
  refine ⟨not_injective_endOp tr hsym hbij hnp, dominantDimension_endOp tr hsym hbij hV,
    CornerE.ext_succ_zero_of_corner_ext_zero hV (fun m ↦ ?_)⟩
  exact ext_subsingleton_of_iso (dualCornerEquiv tr hsym hbij L).symm.toModuleIso (Iso.refl _)
    (m + 1) (hV m)

end IntegralARC.Applications
