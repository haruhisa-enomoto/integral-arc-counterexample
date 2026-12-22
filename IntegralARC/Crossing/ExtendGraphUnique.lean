/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.SixMaps
public import IntegralARC.Crossing.ShuffleCompact

/-! # Uniqueness of `crossingGraphMod R n` from its restriction to `puncturedSquareFD R`

Over an arbitrary commutative ring `R`, proves `crossingGraphMod_unique_of_restrict`: any object
`Z` of `D(crossingFD R)` whose restriction along `crossingInclC R : puncturedSquareFD R → crossingFD R`
is isomorphic to `psGraphMod R n` is isomorphic in `D(crossingFD R)` to `crossingGraphMod R n`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Kernel IntegralARC.Kernel.Env
  IntegralARC.Lift IntegralARC.Line IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open scoped BigOperators TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

set_option backward.isDefEq.respectTransparency false

section GroundKProjGraph

private lemma kProj_ground_psGraphMod (R : Type) [CommRing R] (n : ℕ) :
    kProj (groundDGA R)
      (restrictScalars (baseHom (puncturedSquareFD R).toDGA) (psGraphMod R n)) := by
  classical
  let D := graphRaw R n
  let bv : ∀ v : Fin 8, Module.Basis (Fin (D.dim0 v) ⊕ Fin (D.dim1 v)) R
      ((Fin (D.dim0 v) → R) × (Fin (D.dim1 v) → R)) := fun v ↦
    (Pi.basisFun R (Fin (D.dim0 v))).prod (Pi.basisFun R (Fin (D.dim1 v)))
  let b1 : Module.Basis (Σ v : Fin 8, Fin (D.dim0 v) ⊕ Fin (D.dim1 v)) R (graphModPin R n).M :=
    Pi.basis bv
  let d1 : (Σ v : Fin 8, Fin (D.dim0 v) ⊕ Fin (D.dim1 v)) → ℤ
    | ⟨_, .inl _⟩ => 0
    | ⟨_, .inr _⟩ => 1
  have hb1_mem : ∀ i, b1 i ∈ (graphModPin R n).grading (d1 i) := by
    rintro ⟨v, k | k⟩
    · rw [show b1 ⟨v, .inl k⟩ =
          Pi.single (M := fun u : Fin 8 ↦ (Fin (D.dim0 u) → R) × (Fin (D.dim1 u) → R))
            v (bv v (.inl k)) from Pi.basis_apply bv ⟨v, .inl k⟩]
      intro w
      by_cases hw : w = v
      · subst hw; simp [bv, Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hw]
    · rw [show b1 ⟨v, .inr k⟩ =
          Pi.single (M := fun u : Fin 8 ↦ (Fin (D.dim0 u) → R) × (Fin (D.dim1 u) → R))
            v (bv v (.inr k)) from Pi.basis_apply bv ⟨v, .inr k⟩]
      intro w
      by_cases hw : w = v
      · subst hw; simp [bv, Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hw]
  let b2 := b1.tensorProduct b1
  let d2 (p : _ × _) : ℤ := d1 p.1 + d1 p.2
  refine kProj_ground_of_homogeneous_basis
    (restrictScalars (baseHom (puncturedSquareFD R).toDGA) (psGraphMod R n))
    b2 d2 (fun ⟨i, j⟩ ↦ ?_) (hi := 2) (fun ⟨i, j⟩ ↦ ?_)
  · change (b1.tensorProduct b1) (i, j) ∈ dgExtGrading (graphModPin R n) (graphModPin R n) (d1 i + d1 j)
    rw [Module.Basis.tensorProduct_apply']
    exact Submodule.subset_span ⟨_, _, _, _, hb1_mem i, hb1_mem j, rfl, rfl⟩
  · rcases i with ⟨_, _ | _⟩ <;> rcases j with ⟨_, _ | _⟩ <;> simp [d2, d1]

end GroundKProjGraph

section TwistPairQI

variable {R : Type} [CommRing R]

private lemma gradedHomD_comp_post {A : DifferentialGradedAlgebra.{0, 0} R}
    {U W W' : DifferentialGradedModule.{0, 0, 0} A} (g : W ⟶ W') {m : ℤ}
    (θ : GradedHomR U W m) :
    (gradedHomD m ⟨g.toFun.comp θ.1, fun a u hu ↦ g.map_grading _ _ (θ.2 a u hu)⟩).1 =
      g.toFun.comp (gradedHomD m θ).1 := by
  ext u
  have hgd : g.toFun (W.d (θ.1 u)) = W'.d (g.toFun (θ.1 u)) := LinearMap.congr_fun g.map_d _
  change W'.d (g.toFun (θ.1 u)) - (m.negOnePow : ℤ) • g.toFun (θ.1 (U.d u)) =
    g.toFun (W.d (θ.1 u) - (m.negOnePow : ℤ) • θ.1 (U.d u))
  rw [map_sub, map_zsmul, hgd]

private lemma gradedHomD_comp_pre {A : DifferentialGradedAlgebra.{0, 0} R}
    {U U' W : DifferentialGradedModule.{0, 0, 0} A} (f : U' ⟶ U) {m : ℤ}
    (θ : GradedHomR U W m) :
    (gradedHomD m ⟨θ.1.comp f.toFun, fun a u hu ↦ θ.2 a _ (f.map_grading a u hu)⟩).1 =
      (gradedHomD m θ).1.comp f.toFun := by
  ext u
  have hfd : f.toFun (U'.d u) = U.d (f.toFun u) := LinearMap.congr_fun f.map_d u
  change W.d (θ.1 (f.toFun u)) - (m.negOnePow : ℤ) • θ.1 (f.toFun (U'.d u)) =
    W.d (θ.1 (f.toFun u)) - (m.negOnePow : ℤ) • θ.1 (U.d (f.toFun u))
  rw [hfd]

private lemma envHomAct_comp_post {A : DifferentialGradedAlgebra.{0, 0} R}
    {U W W' : DifferentialGradedModule.{0, 0, 0} A} (g : W ⟶ W')
    (ε : (E A).A) (θ : U.M →ₗ[R] W.M) :
    envHomAct U W' ε (g.toFun.comp θ) = g.toFun.comp (envHomAct U W ε θ) := by
  induction ε using DirectSum.Decomposition.inductionOn (E A).grading with
  | zero => simp [map_zero]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, LinearMap.comp_add]
  | @homogeneous e ε =>
    refine Submodule.span_induction
      (p := fun z _ ↦ envHomAct U W' z (g.toFun.comp θ) = g.toFun.comp (envHomAct U W z θ))
      ?_ (by simp [map_zero])
      (fun _ _ _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2, LinearMap.comp_add])
      (fun c _ _ h ↦ by simp only [map_smul, LinearMap.smul_apply, h, LinearMap.comp_smul])
      (show ε.1 ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) A e from ε.2)
    rintro _ ⟨p, q, r', t, hr', ht, _, rfl⟩
    obtain ⟨r, rfl⟩ := (lo A).surjective r'
    have hr : r ∈ A.grading p := by
      have := ((opposite R A).mem_grading_iff p (lo A r)).mp hr'
      rwa [equiv_lo] at this
    ext u
    induction u using DirectSum.Decomposition.inductionOn U.grading with
    | zero => simp [map_zero]
    | add _ _ h1 h2 => simp only [map_add, LinearMap.comp_apply] at h1 h2 ⊢; rw [h1, h2]
    | @homogeneous a u =>
      simp only [LinearMap.comp_apply]
      change envHomAct U W' (pt A r t) (g.toFun.comp θ) u.1 =
        g.toFun (envHomAct U W (pt A r t) θ u.1)
      rw [envHomAct_pt U W' hr ht _ u.2, envHomAct_pt U W hr ht _ u.2,
        map_zsmul, LinearMap.comp_apply, g.map_smul]

private lemma envHomAct_comp_pre {A : DifferentialGradedAlgebra.{0, 0} R}
    {U U' W : DifferentialGradedModule.{0, 0, 0} A} (f : U' ⟶ U)
    (ε : (E A).A) (θ : U.M →ₗ[R] W.M) :
    envHomAct U' W ε (θ.comp f.toFun) = (envHomAct U W ε θ).comp f.toFun := by
  induction ε using DirectSum.Decomposition.inductionOn (E A).grading with
  | zero => simp [map_zero]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, LinearMap.add_comp]
  | @homogeneous e ε =>
    refine Submodule.span_induction
      (p := fun z _ ↦ envHomAct U' W z (θ.comp f.toFun) = (envHomAct U W z θ).comp f.toFun)
      ?_ (by simp [map_zero])
      (fun _ _ _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2, LinearMap.add_comp])
      (fun c _ _ h ↦ by simp only [map_smul, LinearMap.smul_apply, h, LinearMap.smul_comp])
      (show ε.1 ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra A) A e from ε.2)
    rintro _ ⟨p, q, r', t, hr', ht, _, rfl⟩
    obtain ⟨r, rfl⟩ := (lo A).surjective r'
    have hr : r ∈ A.grading p := by
      have := ((opposite R A).mem_grading_iff p (lo A r)).mp hr'
      rwa [equiv_lo] at this
    ext u
    induction u using DirectSum.Decomposition.inductionOn U'.grading with
    | zero => simp [map_zero]
    | add _ _ h1 h2 => simp only [map_add, LinearMap.comp_apply] at h1 h2 ⊢; rw [h1, h2]
    | @homogeneous a u =>
      simp only [LinearMap.comp_apply]
      change envHomAct U' W (pt A r t) (θ.comp f.toFun) u.1 =
        envHomAct U W (pt A r t) θ (f.toFun u.1)
      rw [envHomAct_pt U' W hr ht _ u.2, envHomAct_pt U W hr ht _ (f.map_grading a u.1 u.2),
        LinearMap.comp_apply, f.map_smul]

private def twistPairPost {A : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι]
    (T : TwistCol.Data (E A) ι) (U : DifferentialGradedModule.{0, 0, 0} A)
    {W W' : DifferentialGradedModule.{0, 0, 0} A} (g : W ⟶ W') :
    GCMap (twistPairComplex T U W) (twistPairComplex T U W') where
  f s :=
    { toFun := fun φ ↦
        ⟨fun k ↦ ⟨g.toFun.comp (φ.1 k).1, fun a u hu ↦ g.map_grading _ _ ((φ.1 k).2 a u hu)⟩,
         fun k ↦ by rw [envHomAct_comp_post, φ.2 k]⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext (by ext; simp))
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext (by ext; simp)) }
  comm s φ := Subtype.ext (funext fun k ↦ Subtype.ext (by
    change (gradedHomD (s + T.deg k) ⟨g.toFun.comp (φ.1 k).1, _⟩).1 -
        (s.negOnePow : ℤ) • ∑ j, envHomAct U W' (T.δ j k) (g.toFun.comp (φ.1 j).1) =
      g.toFun.comp ((gradedHomD (s + T.deg k) (φ.1 k)).1 -
        (s.negOnePow : ℤ) • ∑ j, envHomAct U W (T.δ j k) (φ.1 j).1)
    rw [gradedHomD_comp_post g (φ.1 k)]
    ext u
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Finset.sum_apply, map_sub, map_zsmul, map_sum,
      envHomAct_comp_post g]))

private def twistPairPre {A : DifferentialGradedAlgebra.{0, 0} R} {ι : Type} [Fintype ι]
    (T : TwistCol.Data (E A) ι) {U U' : DifferentialGradedModule.{0, 0, 0} A} (f : U' ⟶ U)
    (W : DifferentialGradedModule.{0, 0, 0} A) :
    GCMap (twistPairComplex T U W) (twistPairComplex T U' W) where
  f s :=
    { toFun := fun φ ↦
        ⟨fun k ↦ ⟨(φ.1 k).1.comp f.toFun, fun a u hu ↦ (φ.1 k).2 a _ (f.map_grading a u hu)⟩,
         fun k ↦ by rw [envHomAct_comp_pre, φ.2 k]⟩
      map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext (by ext; simp))
      map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ Subtype.ext (by ext; simp)) }
  comm s φ := Subtype.ext (funext fun k ↦ Subtype.ext (by
    change (gradedHomD (s + T.deg k) ⟨(φ.1 k).1.comp f.toFun, _⟩).1 -
        (s.negOnePow : ℤ) • ∑ j, envHomAct U' W (T.δ j k) ((φ.1 j).1.comp f.toFun) =
      ((gradedHomD (s + T.deg k) (φ.1 k)).1 -
        (s.negOnePow : ℤ) • ∑ j, envHomAct U W (T.δ j k) (φ.1 j).1).comp f.toFun
    rw [gradedHomD_comp_pre f (φ.1 k)]
    ext u
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, Finset.sum_apply, envHomAct_comp_pre f]))

private lemma toDerived_surj_kProj {A : DifferentialGradedAlgebra.{0, 0} R}
    {P N : DifferentialGradedModule.{0, 0, 0} A} (hP : kProj A P)
    (u : (toDerivedCategory' A).obj P ⟶ (toDerivedCategory' A).obj N) :
    ∃ u₀ : P ⟶ N, (toDerivedCategory' A).map u₀ = u := by
  obtain ⟨uK, huK⟩ := (bijective_q_map_of_leftOrthogonal hP ((toHomotopyCategory A).obj N)).2 u
  obtain ⟨u₀, rfl⟩ := (toHomotopyCategory A).map_surjective uK
  exact ⟨u₀, huK⟩

private def idemCornerHom {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (u : M ⟶ N)
    (e : A.A) (he_m : e ∈ A.grading 0) (he_d : A.d e = 0) :
    idemCorner M e he_m he_d ⟶ idemCorner N e he_m he_d where
  toFun :=
    { toFun := fun x ↦ ⟨u.toFun x.1, by change op e • u.toFun x.1 = _; rw [← u.map_smul, x.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add u.toFun _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul u.toFun r _) }
  map_smul x r := Subtype.ext (by
    change u.toFun ((show R from r) • x.1) = (show R from r) • u.toFun x.1; exact map_smul u.toFun _ _)
  map_grading p x hx := u.map_grading p x.1 hx
  map_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun u.map_d x.1)

private lemma isIso_Q_idemCornerHom {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (u : M ⟶ N)
    (hu : IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map u)))
    (e : A.A) (he_m : e ∈ A.grading 0) (he_d : A.d e = 0) (he_i : e * e = e) :
    IsIso ((quasiIsomorphisms' (groundDGA R)).Q.map
      ((toHomotopyCategory (groundDGA R)).map (idemCornerHom u e he_m he_d))) := by
  have huR := isIso_Q_restrictScalars (baseHom A) u hu
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff] at huR ⊢
  let f := idemCornerHom u e he_m he_d
  let uR := (restrictScalarsFunctor (baseHom A)).map u
  let i : coneModule f ⟶ coneModule uR :=
    { toFun := { toFun := fun ⟨y, x⟩ ↦ (y.1, x.1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun ⟨y, x⟩ r ↦ Prod.ext
        (by change (show R from r) • y.1 = op (algebraMap R A.A (show R from r)) • y.1; rw [op_algebraMap_smul])
        (by change (show R from r) • x.1 = op (algebraMap R A.A (show R from r)) • x.1; rw [op_algebraMap_smul])
      map_grading := fun _ _ h ↦ h, map_d := rfl }
  let r : coneModule uR ⟶ coneModule f :=
    { toFun :=
        { toFun := fun ⟨(y : N.M), (x : M.M)⟩ ↦
            (⟨op e • y, by change op e • op e • y = _; rw [← mul_smul, ← op_mul, he_i]⟩,
             ⟨op e • x, by change op e • op e • x = _; rw [← mul_smul, ← op_mul, he_i]⟩)
          map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (smul_add _ _ _)) (Subtype.ext (smul_add _ _ _))
          map_smul' := fun c ⟨_, _⟩ ↦ Prod.ext (Subtype.ext (smul_comm _ c _)) (Subtype.ext (smul_comm _ c _)) }
      map_smul := fun ⟨(y : N.M), (x : M.M)⟩ c ↦ Prod.ext
        (Subtype.ext (by
          change op e • op (algebraMap R A.A (show R from c)) • y = (show R from c) • op e • y
          rw [op_algebraMap_smul, smul_comm]))
        (Subtype.ext (by
          change op e • op (algebraMap R A.A (show R from c)) • x = (show R from c) • op e • x
          rw [op_algebraMap_smul, smul_comm]))
      map_grading := fun p ⟨(y : N.M), (x : M.M)⟩ hxy ↦
        ⟨N.mem_grading_congr (by omega) (N.smul_mem p 0 y e ((coneGrading_mem p _).mp hxy).1 he_m),
         M.mem_grading_congr (by omega) (M.smul_mem (p + 1) 0 x e ((coneGrading_mem p _).mp hxy).2 he_m)⟩
      map_d := LinearMap.ext fun ⟨(y : N.M), (x : M.M)⟩ ↦ Prod.ext
        (Subtype.ext (by
          change op e • (N.d y + u.toFun x) = N.d (op e • y) + u.toFun (op e • x)
          rw [smul_add, d_op_idem_smul N he_m he_d y, u.map_smul]))
        (Subtype.ext (by
          change op e • (-M.d x) = -M.d (op e • x)
          rw [smul_neg, d_op_idem_smul M he_m he_d x])) }
  exact (FiniteDirectedDGA.acyclic_iff_exists_d_eq _).mpr (acyclic_of_retract i r
    (fun ⟨y, x⟩ ↦ Prod.ext (Subtype.ext y.2) (Subtype.ext x.2)) (exists_d_eq_of_acyclic huR))

/-- Extend a `groundDGA R`-linear map `M → N` to an `R`-linear map. -/
private def groundToR {M N : DifferentialGradedModule.{0, 0, 0} (groundDGA R)}
    (h : M.M →ₗ[(groundDGA R).Aᵐᵒᵖ] N.M) : M.M →ₗ[R] N.M where
  toFun := h
  map_add' := h.map_add
  map_smul' r x := by
    have := h.map_smul (op (algebraMap R (groundDGA R).A r)) x
    simp [op_algebraMap_smul]

private lemma cornerPost_qi {A : DifferentialGradedAlgebra.{0, 0} R}
    (U : DifferentialGradedModule.{0, 0, 0} A)
    {W W' : DifferentialGradedModule.{0, 0, 0} A} (g : W ⟶ W')
    {eL eR : A.A} (heL_m : eL ∈ A.grading 0) (heL_d : A.d eL = 0)
    (heR_m : eR ∈ A.grading 0) (heR_d : A.d eR = 0) (heR_i : eR * eR = eR)
    (gv : idemCorner W' eR heR_m heR_d ⟶ idemCorner W eR heR_m heR_d)
    (hgv : Homotopic (idemCornerHom g eR heR_m heR_d ≫ gv) (𝟙 (idemCorner W eR heR_m heR_d)))
    (hvg : Homotopic (gv ≫ idemCornerHom g eR heR_m heR_d) (𝟙 (idemCorner W' eR heR_m heR_d))) :
    letI : Module A.Aᵐᵒᵖ U.M := U.rmodule
    letI : Module A.Aᵐᵒᵖ W.M := W.rmodule
    letI : Module A.Aᵐᵒᵖ W'.M := W'.rmodule
    (∀ (m : ℤ) (ψ : GradedHomR U W' m),
      envHomAct U W' (pt A eL eR) ψ.1 = ψ.1 → (gradedHomD m ψ).1 = 0 →
      ∃ (θ : GradedHomR U W m) (β : GradedHomR U W' (m - 1)),
        envHomAct U W (pt A eL eR) θ.1 = θ.1 ∧ (gradedHomD m θ).1 = 0 ∧
        envHomAct U W' (pt A eL eR) β.1 = β.1 ∧
        (gradedHomD (m - 1) β).1 = g.toFun.comp θ.1 - ψ.1) ∧
    (∀ (m : ℤ) (θ : GradedHomR U W m) (β : GradedHomR U W' (m - 1)),
      envHomAct U W (pt A eL eR) θ.1 = θ.1 → (gradedHomD m θ).1 = 0 →
      envHomAct U W' (pt A eL eR) β.1 = β.1 →
      (gradedHomD (m - 1) β).1 = g.toFun.comp θ.1 →
      ∃ γ : GradedHomR U W (m - 1),
        envHomAct U W (pt A eL eR) γ.1 = γ.1 ∧ (gradedHomD (m - 1) γ).1 = θ.1) := by
  letI : Module A.Aᵐᵒᵖ U.M := U.rmodule
  letI : Module A.Aᵐᵒᵖ W.M := W.rmodule
  letI : Module A.Aᵐᵒᵖ W'.M := W'.rmodule
  obtain ⟨H₁⟩ := hgv
  obtain ⟨H₂⟩ := hvg
  let pW : W.M →ₗ[R] (idemCorner W eR heR_m heR_d).M :=
    { toFun := fun w ↦ ⟨op eR • w, by change op eR • op eR • w = _; rw [← mul_smul, ← op_mul, heR_i]⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (smul_comm _ r _) }
  let pW' : W'.M →ₗ[R] (idemCorner W' eR heR_m heR_d).M :=
    { toFun := fun w ↦ ⟨op eR • w, by change op eR • op eR • w = _; rw [← mul_smul, ← op_mul, heR_i]⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (smul_comm _ r _) }
  let iW : (idemCorner W eR heR_m heR_d).M →ₗ[R] W.M := (idemCornerSub W eR).subtype
  let iW' : (idemCorner W' eR heR_m heR_d).M →ₗ[R] W'.M := (idemCornerSub W' eR).subtype
  let rL : W'.M →ₗ[R] W.M := iW.comp (gv.toFun.comp pW')
  let K₁ : W.M →ₗ[R] W.M := iW.comp ((groundToR H₁.toLinearMap).comp pW)
  let K₂ : W'.M →ₗ[R] W'.M := iW'.comp ((groundToR H₂.toLinearMap).comp pW')
  have hpW_m : ∀ a (w : W.M), w ∈ W.grading a → pW w ∈ (idemCorner W eR heR_m heR_d).grading a :=
    fun a w hw ↦ by change op eR • w ∈ W.grading a; simpa using W.smul_mem a 0 w eR hw heR_m
  have hpW'_m : ∀ a (w : W'.M), w ∈ W'.grading a → pW' w ∈ (idemCorner W' eR heR_m heR_d).grading a :=
    fun a w hw ↦ by change op eR • w ∈ W'.grading a; simpa using W'.smul_mem a 0 w eR hw heR_m
  have hr_m : ∀ a w, w ∈ W'.grading a → rL w ∈ W.grading a :=
    fun a w hw ↦ gv.map_grading a _ (hpW'_m a w hw)
  have hK₁_m : ∀ a w, w ∈ W.grading a → K₁ w ∈ W.grading (a - 1) :=
    fun a w hw ↦ H₁.map_grading a _ (hpW_m a w hw)
  have hK₂_m : ∀ a w, w ∈ W'.grading a → K₂ w ∈ W'.grading (a - 1) :=
    fun a w hw ↦ H₂.map_grading a _ (hpW'_m a w hw)
  have hr_d : ∀ w, W.d (rL w) = rL (W'.d w) := fun w ↦ by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun gv.map_d (pW' w))
    have h2 : (idemCorner W' eR heR_m heR_d).d (pW' w) = pW' (W'.d w) :=
      Subtype.ext (d_op_idem_smul W' heR_m heR_d w)
    exact h1.symm.trans (congrArg (fun x ↦ (gv.toFun x).1) h2)
  have hr_eR : ∀ w, op eR • rL w = rL w := fun w ↦ (gv.toFun (pW' w)).2
  have hK₁_eR : ∀ w, op eR • K₁ w = K₁ w := fun w ↦ (H₁.toLinearMap (pW w)).2
  have hK₂_eR : ∀ w, op eR • K₂ w = K₂ w := fun w ↦ (H₂.toLinearMap (pW' w)).2
  have hK₁_eq : ∀ w, W.d (K₁ w) + K₁ (W.d w) = rL (g.toFun w) - op eR • w := fun w ↦ by
    have h := congrArg Subtype.val (H₁.homotopy_eq (pW w))
    have hd : (idemCorner W eR heR_m heR_d).d (pW w) = pW (W.d w) :=
      Subtype.ext (d_op_idem_smul W heR_m heR_d w)
    have hgw : (idemCornerHom g eR heR_m heR_d).toFun (pW w) = pW' (g.toFun w) :=
      Subtype.ext (g.map_smul w eR)
    change (gv.toFun ((idemCornerHom g eR heR_m heR_d).toFun (pW w))).1 - op eR • w =
      W.d (K₁ w) + (H₁.toLinearMap ((idemCorner W eR heR_m heR_d).d (pW w))).1 at h
    rw [hd, hgw] at h; exact h.symm
  have hK₂_eq : ∀ w, W'.d (K₂ w) + K₂ (W'.d w) = g.toFun (rL w) - op eR • w := fun w ↦ by
    have h := congrArg Subtype.val (H₂.homotopy_eq (pW' w))
    have hd : (idemCorner W' eR heR_m heR_d).d (pW' w) = pW' (W'.d w) :=
      Subtype.ext (d_op_idem_smul W' heR_m heR_d w)
    change g.toFun (rL w) - op eR • w =
      W'.d (K₂ w) + (H₂.toLinearMap ((idemCorner W' eR heR_m heR_d).d (pW' w))).1 at h
    rw [hd] at h; exact h.symm
  have inv_eL_R : ∀ (M : DifferentialGradedModule.{0, 0, 0} A) (φ : U.M →ₗ[R] M.M),
      letI := M.rmodule
      envHomAct U M (pt A eL eR) φ = φ ↔ (∀ u, op eR • φ (op eL • u) = φ u) :=
    fun M φ ↦ ⟨fun h u ↦ (envHomAct_pt_deg0 U M heL_m heR_m φ u).symm.trans (LinearMap.congr_fun h u),
      fun h ↦ LinearMap.ext fun u ↦ (envHomAct_pt_deg0 U M heL_m heR_m φ u).trans (h u)⟩
  constructor
  · intro m ψ hψ_i hψ_d
    have hψ_u : ∀ u, op eR • ψ.1 (op eL • u) = ψ.1 u := (inv_eL_R W' ψ.1).mp hψ_i
    have hψ_eR : ∀ u, op eR • ψ.1 u = ψ.1 u := fun u ↦ by
      rw [← hψ_u u, ← mul_smul, ← op_mul, heR_i]
    have hψ_eL : ∀ u, ψ.1 (op eL • u) = ψ.1 u := fun u ↦ by
      have := hψ_u u; rw [hψ_eR] at this; exact this
    refine ⟨⟨rL.comp ψ.1, fun a u hu ↦ hr_m _ _ (ψ.2 a u hu)⟩,
      ⟨K₂.comp ψ.1, fun a u hu ↦ W'.mem_grading_congr (by omega) (hK₂_m _ _ (ψ.2 a u hu))⟩,
      (inv_eL_R W _).mpr fun u ↦ by simp [hr_eR, hψ_eL],
      LinearMap.ext fun u ↦ by
        have hd := LinearMap.congr_fun hψ_d u
        change W'.d (ψ.1 u) - (m.negOnePow : ℤ) • ψ.1 (U.d u) = 0 at hd
        change W.d (rL (ψ.1 u)) - (m.negOnePow : ℤ) • rL (ψ.1 (U.d u)) = 0
        rw [hr_d, ← map_zsmul, ← map_sub, hd, map_zero],
      (inv_eL_R W' _).mpr fun u ↦ by simp [hK₂_eR, hψ_eL],
      LinearMap.ext fun u ↦ by
        have hd := LinearMap.congr_fun hψ_d u
        change W'.d (ψ.1 u) - (m.negOnePow : ℤ) • ψ.1 (U.d u) = 0 at hd
        have hdu : (m.negOnePow : ℤ) • ψ.1 (U.d u) = W'.d (ψ.1 u) := (sub_eq_zero.mp hd).symm
        change W'.d (K₂ (ψ.1 u)) - ((m - 1).negOnePow : ℤ) • K₂ (ψ.1 (U.d u)) =
          g.toFun (rL (ψ.1 u)) - ψ.1 u
        rw [fte_negOnePow_sub_one, neg_smul, sub_neg_eq_add, ← map_zsmul, hdu, hK₂_eq, hψ_eR]⟩
  · intro m θ β hθ_i hθ_d hβ_i hβ_d
    have hθ_u := (inv_eL_R W θ.1).mp hθ_i
    have hθ_eR : ∀ u, op eR • θ.1 u = θ.1 u := fun u ↦ by rw [← hθ_u u, ← mul_smul, ← op_mul, heR_i]
    have hθ_eL : ∀ u, θ.1 (op eL • u) = θ.1 u := fun u ↦ by have := hθ_u u; rwa [hθ_eR] at this
    have hβ_u := (inv_eL_R W' β.1).mp hβ_i
    have hβ_eR : ∀ u, op eR • β.1 u = β.1 u := fun u ↦ by rw [← hβ_u u, ← mul_smul, ← op_mul, heR_i]
    have hβ_eL : ∀ u, β.1 (op eL • u) = β.1 u := fun u ↦ by have := hβ_u u; rwa [hβ_eR] at this
    refine ⟨⟨rL.comp β.1 - K₁.comp θ.1, fun a u hu ↦
        sub_mem (hr_m _ _ (β.2 a u hu)) (W.mem_grading_congr (by omega) (hK₁_m _ _ (θ.2 a u hu)))⟩,
      (inv_eL_R W _).mpr fun u ↦ by
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, smul_sub, hr_eR, hK₁_eR, hθ_eL, hβ_eL],
      LinearMap.ext fun u ↦ by
        have hdθ : (m.negOnePow : ℤ) • θ.1 (U.d u) = W.d (θ.1 u) := by
          have := LinearMap.congr_fun hθ_d u
          exact (sub_eq_zero.mp this).symm
        have hdβ : W'.d (β.1 u) - ((m - 1).negOnePow : ℤ) • β.1 (U.d u) = g.toFun (θ.1 u) :=
          LinearMap.congr_fun hβ_d u
        change W.d (rL (β.1 u) - K₁ (θ.1 u)) -
            ((m - 1).negOnePow : ℤ) • (rL (β.1 (U.d u)) - K₁ (θ.1 (U.d u))) = θ.1 u
        rw [map_sub, hr_d, smul_sub, sub_sub_sub_comm, ← map_zsmul rL, ← map_sub rL, hdβ,
          fte_negOnePow_sub_one, neg_smul, sub_neg_eq_add, ← map_zsmul K₁, hdθ, hK₁_eq, hθ_eR,
          sub_sub_cancel]⟩

private lemma cornerPre_qi {A : DifferentialGradedAlgebra.{0, 0} R}
    {U U' : DifferentialGradedModule.{0, 0, 0} A} (f : U' ⟶ U)
    (W : DifferentialGradedModule.{0, 0, 0} A)
    {eL eR : A.A} (heL_m : eL ∈ A.grading 0) (heL_d : A.d eL = 0) (heL_i : eL * eL = eL)
    (heR_m : eR ∈ A.grading 0) (heR_i : eR * eR = eR)
    (fv : idemCorner U eL heL_m heL_d ⟶ idemCorner U' eL heL_m heL_d)
    (hfv : Homotopic (idemCornerHom f eL heL_m heL_d ≫ fv) (𝟙 (idemCorner U' eL heL_m heL_d)))
    (hvf : Homotopic (fv ≫ idemCornerHom f eL heL_m heL_d) (𝟙 (idemCorner U eL heL_m heL_d))) :
    letI : Module A.Aᵐᵒᵖ U.M := U.rmodule
    letI : Module A.Aᵐᵒᵖ U'.M := U'.rmodule
    letI : Module A.Aᵐᵒᵖ W.M := W.rmodule
    (∀ (m : ℤ) (ψ : GradedHomR U' W m),
      envHomAct U' W (pt A eL eR) ψ.1 = ψ.1 → (gradedHomD m ψ).1 = 0 →
      ∃ (θ : GradedHomR U W m) (β : GradedHomR U' W (m - 1)),
        envHomAct U W (pt A eL eR) θ.1 = θ.1 ∧ (gradedHomD m θ).1 = 0 ∧
        envHomAct U' W (pt A eL eR) β.1 = β.1 ∧
        (gradedHomD (m - 1) β).1 = θ.1.comp f.toFun - ψ.1) ∧
    (∀ (m : ℤ) (θ : GradedHomR U W m) (β : GradedHomR U' W (m - 1)),
      envHomAct U W (pt A eL eR) θ.1 = θ.1 → (gradedHomD m θ).1 = 0 →
      envHomAct U' W (pt A eL eR) β.1 = β.1 →
      (gradedHomD (m - 1) β).1 = θ.1.comp f.toFun →
      ∃ γ : GradedHomR U W (m - 1),
        envHomAct U W (pt A eL eR) γ.1 = γ.1 ∧ (gradedHomD (m - 1) γ).1 = θ.1) := by
  letI : Module A.Aᵐᵒᵖ U.M := U.rmodule
  letI : Module A.Aᵐᵒᵖ U'.M := U'.rmodule
  letI : Module A.Aᵐᵒᵖ W.M := W.rmodule
  obtain ⟨H₁⟩ := hfv
  obtain ⟨H₂⟩ := hvf
  let pU : U.M →ₗ[R] (idemCorner U eL heL_m heL_d).M :=
    { toFun := fun u ↦ ⟨op eL • u, by change op eL • op eL • u = _; rw [← mul_smul, ← op_mul, heL_i]⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (smul_comm _ r _) }
  let pU' : U'.M →ₗ[R] (idemCorner U' eL heL_m heL_d).M :=
    { toFun := fun u ↦ ⟨op eL • u, by change op eL • op eL • u = _; rw [← mul_smul, ← op_mul, heL_i]⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
      map_smul' := fun r _ ↦ Subtype.ext (smul_comm _ r _) }
  let rL : U.M →ₗ[R] U'.M := (idemCornerSub U' eL).subtype.comp (fv.toFun.comp pU)
  let K₁ : U'.M →ₗ[R] U'.M := (idemCornerSub U' eL).subtype.comp ((groundToR H₁.toLinearMap).comp pU')
  let K₂ : U.M →ₗ[R] U.M := (idemCornerSub U eL).subtype.comp ((groundToR H₂.toLinearMap).comp pU)
  have hpU_m : ∀ a (u : U.M), u ∈ U.grading a → pU u ∈ (idemCorner U eL heL_m heL_d).grading a :=
    fun a u hu ↦ by change op eL • u ∈ U.grading a; simpa using U.smul_mem a 0 u eL hu heL_m
  have hpU'_m : ∀ a (u : U'.M), u ∈ U'.grading a → pU' u ∈ (idemCorner U' eL heL_m heL_d).grading a :=
    fun a u hu ↦ by change op eL • u ∈ U'.grading a; simpa using U'.smul_mem a 0 u eL hu heL_m
  have hr_m : ∀ a u, u ∈ U.grading a → rL u ∈ U'.grading a :=
    fun a u hu ↦ fv.map_grading a _ (hpU_m a u hu)
  have hK₁_m : ∀ a u, u ∈ U'.grading a → K₁ u ∈ U'.grading (a - 1) :=
    fun a u hu ↦ H₁.map_grading a _ (hpU'_m a u hu)
  have hK₂_m : ∀ a u, u ∈ U.grading a → K₂ u ∈ U.grading (a - 1) :=
    fun a u hu ↦ H₂.map_grading a _ (hpU_m a u hu)
  have hr_d : ∀ u, U'.d (rL u) = rL (U.d u) := fun u ↦ by
    have h1 := congrArg Subtype.val (LinearMap.congr_fun fv.map_d (pU u))
    have h2 : (idemCorner U eL heL_m heL_d).d (pU u) = pU (U.d u) :=
      Subtype.ext (d_op_idem_smul U heL_m heL_d u)
    exact h1.symm.trans (congrArg (fun x ↦ (fv.toFun x).1) h2)
  have hr_eL : ∀ u, rL (op eL • u) = rL u := fun u ↦
    congrArg (fun x ↦ (fv.toFun x).1) (Subtype.ext (by change op eL • op eL • u = op eL • u; rw [← mul_smul, ← op_mul, heL_i]))
  have hK₁_eL : ∀ u, K₁ (op eL • u) = K₁ u := fun u ↦
    congrArg (fun x ↦ (H₁.toLinearMap x).1) (Subtype.ext (by change op eL • op eL • u = op eL • u; rw [← mul_smul, ← op_mul, heL_i]))
  have hK₂_eL : ∀ u, K₂ (op eL • u) = K₂ u := fun u ↦
    congrArg (fun x ↦ (H₂.toLinearMap x).1) (Subtype.ext (by change op eL • op eL • u = op eL • u; rw [← mul_smul, ← op_mul, heL_i]))
  have hK₁_eq : ∀ u, U'.d (K₁ u) + K₁ (U'.d u) = rL (f.toFun u) - op eL • u := fun u ↦ by
    have h := congrArg Subtype.val (H₁.homotopy_eq (pU' u))
    have hd : (idemCorner U' eL heL_m heL_d).d (pU' u) = pU' (U'.d u) :=
      Subtype.ext (d_op_idem_smul U' heL_m heL_d u)
    have hfu : (idemCornerHom f eL heL_m heL_d).toFun (pU' u) = pU (f.toFun u) :=
      Subtype.ext (f.map_smul u eL)
    change (fv.toFun ((idemCornerHom f eL heL_m heL_d).toFun (pU' u))).1 - op eL • u =
      U'.d (K₁ u) + (H₁.toLinearMap ((idemCorner U' eL heL_m heL_d).d (pU' u))).1 at h
    rw [hd, hfu] at h; exact h.symm
  have hK₂_eq : ∀ u, U.d (K₂ u) + K₂ (U.d u) = f.toFun (rL u) - op eL • u := fun u ↦ by
    have h := congrArg Subtype.val (H₂.homotopy_eq (pU u))
    have hd : (idemCorner U eL heL_m heL_d).d (pU u) = pU (U.d u) :=
      Subtype.ext (d_op_idem_smul U heL_m heL_d u)
    change f.toFun (rL u) - op eL • u =
      U.d (K₂ u) + (H₂.toLinearMap ((idemCorner U eL heL_m heL_d).d (pU u))).1 at h
    rw [hd] at h; exact h.symm
  have inv_eL_R : ∀ (M : DifferentialGradedModule.{0, 0, 0} A) (φ : M.M →ₗ[R] W.M),
      letI := M.rmodule
      envHomAct M W (pt A eL eR) φ = φ ↔ (∀ u, op eR • φ (op eL • u) = φ u) :=
    fun M φ ↦ ⟨fun h u ↦ (envHomAct_pt_deg0 M W heL_m heR_m φ u).symm.trans (LinearMap.congr_fun h u),
      fun h ↦ LinearMap.ext fun u ↦ (envHomAct_pt_deg0 M W heL_m heR_m φ u).trans (h u)⟩
  constructor
  · intro m ψ hψ_i hψ_d
    have hψ_u := (inv_eL_R U' ψ.1).mp hψ_i
    have hψ_eR : ∀ u, op eR • ψ.1 u = ψ.1 u := fun u ↦ by rw [← hψ_u u, ← mul_smul, ← op_mul, heR_i]
    have hψ_eL : ∀ u, ψ.1 (op eL • u) = ψ.1 u := fun u ↦ by have := hψ_u u; rwa [hψ_eR] at this
    refine ⟨⟨ψ.1.comp rL, fun a u hu ↦ ψ.2 a _ (hr_m a u hu)⟩,
      ⟨(m.negOnePow : ℤ) • (ψ.1.comp K₁), fun a u hu ↦
        zsmul_mem (W.mem_grading_congr (by omega) (ψ.2 _ _ (hK₁_m a u hu))) _⟩,
      (inv_eL_R U _).mpr fun u ↦ by simp [hr_eL, hψ_eR],
      LinearMap.ext fun u ↦ by
        have hd := LinearMap.congr_fun hψ_d (rL u)
        change W.d (ψ.1 (rL u)) - (m.negOnePow : ℤ) • ψ.1 (U'.d (rL u)) = 0 at hd
        change W.d (ψ.1 (rL u)) - (m.negOnePow : ℤ) • ψ.1 (rL (U.d u)) = 0
        rwa [← hr_d],
      (inv_eL_R U' _).mpr fun u ↦ by simp [hK₁_eL, smul_comm _ (m.negOnePow : ℤ), hψ_eR],
      LinearMap.ext fun u ↦ by
        have hd : W.d (ψ.1 (K₁ u)) = (m.negOnePow : ℤ) • ψ.1 (U'.d (K₁ u)) :=
          sub_eq_zero.mp (LinearMap.congr_fun hψ_d (K₁ u))
        change W.d ((m.negOnePow : ℤ) • ψ.1 (K₁ u)) -
            ((m - 1).negOnePow : ℤ) • ((m.negOnePow : ℤ) • ψ.1 (K₁ (U'.d u))) =
          ψ.1 (rL (f.toFun u)) - ψ.1 u
        rw [map_zsmul, hd, smul_smul, fte_negOnePow_sq, one_zsmul, fte_negOnePow_sub_one,
          neg_smul, sub_neg_eq_add, smul_smul, fte_negOnePow_sq, one_zsmul, ← map_add, hK₁_eq,
          map_sub, hψ_eL]⟩
  · intro m θ β hθ_i hθ_d hβ_i hβ_d
    have hθ_u := (inv_eL_R U θ.1).mp hθ_i
    have hθ_eR : ∀ u, op eR • θ.1 u = θ.1 u := fun u ↦ by rw [← hθ_u u, ← mul_smul, ← op_mul, heR_i]
    have hθ_eL : ∀ u, θ.1 (op eL • u) = θ.1 u := fun u ↦ by have := hθ_u u; rwa [hθ_eR] at this
    have hβ_u := (inv_eL_R U' β.1).mp hβ_i
    have hβ_eR : ∀ u, op eR • β.1 u = β.1 u := fun u ↦ by rw [← hβ_u u, ← mul_smul, ← op_mul, heR_i]
    refine ⟨⟨β.1.comp rL - (m.negOnePow : ℤ) • (θ.1.comp K₂), fun a u hu ↦
        sub_mem (β.2 a _ (hr_m a u hu))
          (zsmul_mem (W.mem_grading_congr (by omega) (θ.2 _ _ (hK₂_m a u hu))) _)⟩,
      (inv_eL_R U _).mpr fun u ↦ by
        simp [hr_eL, hK₂_eL, smul_sub, smul_comm _ (m.negOnePow : ℤ), hβ_eR, hθ_eR],
      LinearMap.ext fun u ↦ by
        have hdθ : W.d (θ.1 (K₂ u)) = (m.negOnePow : ℤ) • θ.1 (U.d (K₂ u)) :=
          sub_eq_zero.mp (LinearMap.congr_fun hθ_d (K₂ u))
        have hdβ : W.d (β.1 (rL u)) - ((m - 1).negOnePow : ℤ) • β.1 (U'.d (rL u)) =
            θ.1 (f.toFun (rL u)) := LinearMap.congr_fun hβ_d (rL u)
        change W.d (β.1 (rL u) - (m.negOnePow : ℤ) • θ.1 (K₂ u)) -
            ((m - 1).negOnePow : ℤ) • (β.1 (rL (U.d u)) - (m.negOnePow : ℤ) • θ.1 (K₂ (U.d u))) = θ.1 u
        rw [map_sub, map_zsmul, hdθ, smul_smul, fte_negOnePow_sq, one_zsmul, smul_sub,
          fte_negOnePow_sub_one, neg_smul, smul_smul, neg_mul, fte_negOnePow_sq, neg_smul, one_zsmul]
        rw [show W.d (β.1 (rL u)) - θ.1 (U.d (K₂ u)) -
            (-((m.negOnePow : ℤ) • β.1 (rL (U.d u))) - -θ.1 (K₂ (U.d u))) =
            (W.d (β.1 (rL u)) + (m.negOnePow : ℤ) • β.1 (U'.d (rL u))) -
              θ.1 (U.d (K₂ u) + K₂ (U.d u)) by rw [hr_d, map_add]; abel]
        rw [show W.d (β.1 (rL u)) + (m.negOnePow : ℤ) • β.1 (U'.d (rL u)) = θ.1 (f.toFun (rL u)) by
          rw [fte_negOnePow_sub_one, neg_smul, sub_neg_eq_add] at hdβ; exact hdβ]
        rw [hK₂_eq, map_sub, hθ_eL, sub_sub_cancel]⟩

private lemma gc_d_cast_d (X : ProjectiveLine.GradedComplex R) {s t : ℤ} (h : s + 1 = t) (x : X.X s) :
    X.d t (X.cast h (X.d s x)) = 0 := by
  subst h; exact X.d_comp s x

private lemma gc_cast_d_cast (X : ProjectiveLine.GradedComplex R) {s t : ℤ} (h : s = t)
    (h1 : t + 1 = s + 1) (x : X.X s) :
    X.cast h1 (X.d t (X.cast h x)) = X.d s x := by
  subst h; rfl

private lemma gc_d_cast (X : ProjectiveLine.GradedComplex R) {s t : ℤ} (h : s = t)
    (h1 : s + 1 = t + 1) (x : X.X s) :
    X.d t (X.cast h x) = X.cast h1 (X.d s x) := by
  subst h; rfl

private lemma gc_cast_rfl (X : ProjectiveLine.GradedComplex R) {s : ℤ} (h : s = s) (x : X.X s) :
    X.cast h x = x := rfl

private lemma gc_cast_cast (X : ProjectiveLine.GradedComplex R) {s t r : ℤ}
    (h1 : s = t) (h2 : t = r) (x : X.X s) : X.cast h2 (X.cast h1 x) = X.cast (h1.trans h2) x := by
  subst h1 h2; rfl

private lemma gc_cast_comp_f {X Y : ProjectiveLine.GradedComplex R} (Φ : GCMap X Y) {s t : ℤ}
    (h : s + 1 = t) (x : X.X s) :
    Y.cast h (Y.d s (Φ.f s x)) = Φ.f t (X.cast h (X.d s x)) := by
  rw [Φ.comm, Φ.cast_f]

private lemma filt_five_lemma {X Y : ProjectiveLine.GradedComplex R} (Φ : GCMap X Y)
    (inFX : ℕ → ∀ {s : ℤ}, X.X s → Prop) (inFY : ℕ → ∀ {s : ℤ}, Y.X s → Prop)
    (hFX_sub : ∀ m {s : ℤ} {x y : X.X s}, inFX m x → inFX m y → inFX m (x - y))
    (hFX_add : ∀ m {s : ℤ} {x y : X.X s}, inFX m x → inFX m y → inFX m (x + y))
    (hFX_zero : ∀ m (s : ℤ), inFX m (0 : X.X s))
    (hFX_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ {s : ℤ} {x : X.X s}, inFX m₂ x → inFX m₁ x)
    (hFX_cast : ∀ m {s t : ℤ} (h : s = t) {x : X.X s}, inFX m x → inFX m (X.cast h x))
    (hFY_sub : ∀ m {s : ℤ} {x y : Y.X s}, inFY m x → inFY m y → inFY m (x - y))
    (hFY_zero : ∀ m (s : ℤ), inFY m (0 : Y.X s))
    (hFY_mono : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ {s : ℤ} {x : Y.X s}, inFY m₂ x → inFY m₁ x)
    (hFY_cast : ∀ m {s t : ℤ} (h : s = t) {x : Y.X s}, inFY m x → inFY m (Y.cast h x))
    (hΦ_F : ∀ m {s : ℤ} {x : X.X s}, inFX m x → inFY m (Φ.f s x))
    (N : ℕ) (hX_N : ∀ s (x : X.X s), inFX N x → x = 0)
    (hY_N : ∀ s (y : Y.X s), inFY N y → y = 0)
    (hstep_surj : ∀ m s (y : Y.X s), inFY m y → inFY (m + 1) (Y.d s y) →
      ∃ (a : X.X s) (b : Y.X (s - 1)), inFX m a ∧ inFY m b ∧
        inFX (m + 1) (X.d s a) ∧
        inFY (m + 1) (Φ.f s a - y - Y.cast (by omega) (Y.d (s - 1) b)))
    (hstep_inj : ∀ m s (x : X.X s) (b : Y.X (s - 1)),
      inFX m x → inFY m b → inFX (m + 1) (X.d s x) →
      inFY (m + 1) (Y.cast (by omega) (Y.d (s - 1) b) - Φ.f s x) →
      ∃ c : X.X (s - 1), inFX m c ∧
        inFX (m + 1) (x - X.cast (by omega) (X.d (s - 1) c))) :
    ∀ m s,
      (∀ y : Y.X s, inFY m y → Y.d s y = 0 →
        ∃ (x : X.X s) (b : Y.X (s - 1)), inFX m x ∧ inFY m b ∧ X.d s x = 0 ∧
          Y.cast (by omega) (Y.d (s - 1) b) = Φ.f s x - y) ∧
      (∀ (x : X.X s) (b : Y.X (s - 1)), inFX m x → inFY m b → X.d s x = 0 →
        Y.cast (by omega) (Y.d (s - 1) b) = Φ.f s x →
        ∃ c : X.X (s - 1), inFX m c ∧ X.cast (by omega) (X.d (s - 1) c) = x) := by
  have main : ∀ d : ℕ, d ≤ N → ∀ s,
      (∀ y : Y.X s, inFY (N - d) y → Y.d s y = 0 →
        ∃ (x : X.X s) (b : Y.X (s - 1)), inFX (N - d) x ∧ inFY (N - d) b ∧ X.d s x = 0 ∧
          Y.cast (by omega) (Y.d (s - 1) b) = Φ.f s x - y) ∧
      (∀ (x : X.X s) (b : Y.X (s - 1)), inFX (N - d) x → inFY (N - d) b → X.d s x = 0 →
        Y.cast (by omega) (Y.d (s - 1) b) = Φ.f s x →
        ∃ c : X.X (s - 1), inFX (N - d) c ∧ X.cast (by omega) (X.d (s - 1) c) = x) := by
    intro d
    induction d with
    | zero =>
      intro _ s; rw [Nat.sub_zero]
      exact ⟨fun y hy _ ↦ ⟨0, 0, hFX_zero _ _, hFY_zero _ _, map_zero _, by
          rw [map_zero, map_zero, map_zero, hY_N s y hy, sub_self]⟩,
        fun x _ hx _ _ _ ↦ ⟨0, hFX_zero _ _, by rw [map_zero, map_zero, hX_N s x hx]⟩⟩
    | succ d ih =>
      intro hd s
      set m := N - (d + 1)
      have hm1 : N - d = m + 1 := by omega
      have ih' := fun t ↦ by have := ih (Nat.le_of_succ_le hd) t; rwa [hm1] at this
      have hm_le : m ≤ m + 1 := Nat.le_succ m
      constructor
      · intro y hy hdy
        obtain ⟨a, b, ha, hb, hda, hr⟩ := hstep_surj m s y hy (by rw [hdy]; exact hFY_zero _ _)
        set r := Φ.f s a - y - Y.cast (by omega : s - 1 + 1 = s) (Y.d (s - 1) b)
        have hdr : Y.d s r = Φ.f (s + 1) (X.d s a) := by
          simp only [r, map_sub, Φ.comm, hdy, gc_d_cast_d, sub_zero]
        obtain ⟨a1', ha1', hda1'⟩ := (ih' (s + 1)).2 (X.d s a) (Y.cast (by omega) r)
          hda (hFY_cast _ _ hr) (X.d_comp s a) (by rw [gc_cast_d_cast, hdr])
        set a1 := X.cast (by omega : s + 1 - 1 = s) a1'
        have ha1 : inFX (m + 1) a1 := hFX_cast _ _ ha1'
        have hda1 : X.d s a1 = X.d s a := by rw [gc_d_cast X _ (by omega : s + 1 - 1 + 1 = s + 1), hda1']
        set y' := Φ.f s a1 - r
        have hy' : inFY (m + 1) y' := hFY_sub _ (hΦ_F _ ha1) hr
        have hdy' : Y.d s y' = 0 := by simp only [y', map_sub, Φ.comm, hda1, hdr, sub_self]
        obtain ⟨a2, b1, ha2, hb1, hda2, hdb1⟩ := (ih' s).1 y' hy' hdy'
        refine ⟨a - a1 + a2, b + b1,
          hFX_add _ (hFX_sub _ ha (hFX_mono hm_le ha1)) (hFX_mono hm_le ha2),
          ?_,
          by simp only [map_add, map_sub, hda1, sub_self, hda2, add_zero], ?_⟩
        · have : b + b1 = b - (0 - b1) := by abel
          rw [this]; exact hFY_sub _ hb (hFY_sub _ (hFY_zero _ _) (hFY_mono hm_le hb1))
        · simp only [map_add, map_sub, hdb1, y', r]; abel
      · intro x b hx hb hdx hdb
        obtain ⟨c, hc, hx'⟩ := hstep_inj m s x b hx hb (by rw [hdx]; exact hFX_zero _ _)
          (by rw [hdb, sub_self]; exact hFY_zero _ _)
        set x' := x - X.cast (by omega : s - 1 + 1 = s) (X.d (s - 1) c)
        set b' := b - Φ.f (s - 1) c
        have hb' : inFY m b' := hFY_sub _ hb (hΦ_F _ hc)
        have hdb' : Y.cast (by omega : s - 1 + 1 = s) (Y.d (s - 1) b') = Φ.f s x' := by
          simp only [b', x', map_sub, hdb, gc_cast_comp_f]
        have hdb'_m1 : inFY (m + 1) (Y.d (s - 1) b') := by
          have := hFY_cast (m + 1) (by omega : s = s - 1 + 1) (hΦ_F (m + 1) hx')
          have hc2 : Y.cast (by omega : s = s - 1 + 1) (Φ.f s x') = Y.d (s - 1) b' := by
            rw [← hdb', gc_cast_cast, gc_cast_rfl]
          rwa [hc2] at this
        obtain ⟨z, w, hz, hw, hdz, hb''_neg⟩ := hstep_surj m (s - 1) b' hb' hdb'_m1
        set x'' := x' - X.cast (by omega : s - 1 + 1 = s) (X.d (s - 1) z)
        set b'' := b' - Φ.f (s - 1) z +
          Y.cast (by omega : s - 1 - 1 + 1 = s - 1) (Y.d (s - 1 - 1) w)
        have hx'' : inFX (m + 1) x'' := hFX_sub _ hx' (hFX_cast _ _ hdz)
        have hb'' : inFY (m + 1) b'' := by
          have heq : b'' = 0 - (Φ.f (s - 1) z - b' -
              Y.cast (by omega : s - 1 - 1 + 1 = s - 1) (Y.d (s - 1 - 1) w)) := by dsimp [b'']; abel
          rw [heq]; exact hFY_sub _ (hFY_zero _ _) hb''_neg
        have hdx'' : X.d s x'' = 0 := by simp only [x'', x', map_sub, hdx, gc_d_cast_d, sub_self]
        have hdb'' : Y.cast (by omega : s - 1 + 1 = s) (Y.d (s - 1) b'') = Φ.f s x'' := by
          simp only [b'', x'', map_add, map_sub, hdb', gc_cast_comp_f, gc_d_cast_d, map_zero, add_zero]
        obtain ⟨c1, hc1, hdc1⟩ := (ih' s).2 x'' b'' hx'' hb'' hdx'' hdb''
        exact ⟨c + z + c1,
          hFX_add _ (hFX_add _ hc hz) (hFX_mono hm_le hc1),
          by simp only [map_add, hdc1, x'', x']; abel⟩
  intro m s
  by_cases hm : m ≤ N
  · have := main (N - m) (Nat.sub_le N m) s
    rwa [Nat.sub_sub_self hm] at this
  · have hNm : N ≤ m := by omega
    exact ⟨fun y hy _ ↦ ⟨0, 0, hFX_zero _ _, hFY_zero _ _, map_zero _, by
        rw [map_zero, map_zero, map_zero, hY_N s y (hFY_mono hNm hy), sub_self]⟩,
      fun x _ hx _ _ _ ↦ ⟨0, hFX_zero _ _, by rw [map_zero, map_zero, hX_N s x (hFX_mono hNm hx)]⟩⟩

/-- Entrywise quasi-isomorphism on a strictly weighted `twistPairComplex`. -/
private lemma twistPairFilt_qi {A : DifferentialGradedAlgebra.{0, 0} R} {ι : Type}
    [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    (wt : ι → ℕ) (hwt : ∀ j k, T.δ j k ≠ 0 → wt j < wt k)
    {U W U' W' : DifferentialGradedModule.{0, 0, 0} A}
    (Φ : GCMap (twistPairComplex T U W) (twistPairComplex T U' W'))
    (φ : ι → ∀ m : ℤ, GradedHomR U W m → GradedHomR U' W' m)
    (hΦ : ∀ s x k, ((Φ.f s x).1 k).1 = (φ k (s + T.deg k) (x.1 k)).1)
    (hφ_zero : ∀ k m, (φ k m 0).1 = 0)
    (hφ_surj : ∀ (k : ι) (m : ℤ) (ψ : GradedHomR U' W' m),
      envHomAct U' W' (T.f k) ψ.1 = ψ.1 → (gradedHomD m ψ).1 = 0 →
      ∃ (θ : GradedHomR U W m) (β : GradedHomR U' W' (m - 1)),
        envHomAct U W (T.f k) θ.1 = θ.1 ∧ (gradedHomD m θ).1 = 0 ∧
        envHomAct U' W' (T.f k) β.1 = β.1 ∧
        (gradedHomD (m - 1) β).1 = (φ k m θ).1 - ψ.1)
    (hφ_inj : ∀ (k : ι) (m : ℤ) (θ : GradedHomR U W m) (β : GradedHomR U' W' (m - 1)),
      envHomAct U W (T.f k) θ.1 = θ.1 → (gradedHomD m θ).1 = 0 →
      envHomAct U' W' (T.f k) β.1 = β.1 →
      (gradedHomD (m - 1) β).1 = (φ k m θ).1 →
      ∃ γ : GradedHomR U W (m - 1),
        envHomAct U W (T.f k) γ.1 = γ.1 ∧ (gradedHomD (m - 1) γ).1 = θ.1) :
    IsQuasiIso Φ := by
  let N := Finset.univ.sup wt + 1
  have hltN : ∀ k : ι, wt k < N := fun k ↦ Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k))
  let inF (X Y : DifferentialGradedModule.{0, 0, 0} A) (m : ℕ) {s : ℤ}
      (x : twistPairSub T X Y s) : Prop := ∀ k, wt k < m → (x.1 k).1 = 0
  have hinF_d : ∀ (X Y : DifferentialGradedModule.{0, 0, 0} A) (m : ℕ) {s : ℤ}
      (x : twistPairSub T X Y s), inF X Y m x →
      ∀ k, wt k ≤ m → (((twistPairComplex T X Y).d s x).1 k).1 =
        (gradedHomD (s + T.deg k) (x.1 k)).1 := by
    intro X Y m s x hx k hk
    change (gradedHomD (s + T.deg k) (x.1 k)).1 -
      (s.negOnePow : ℤ) • ∑ j, envHomAct X Y (T.δ j k) (x.1 j).1 = _
    have hsum : ∑ j, envHomAct X Y (T.δ j k) (x.1 j).1 = 0 := Finset.sum_eq_zero fun j _ ↦ by
      by_cases hδ : T.δ j k = 0
      · rw [hδ, map_zero, LinearMap.zero_apply]
      · rw [hx j (by have := hwt j k hδ; omega), map_zero]
    rw [hsum, smul_zero, sub_zero]
  have hcast_d : ∀ (X Y : DifferentialGradedModule.{0, 0, 0} A) {s t : ℤ} (h : s = t)
      (x : twistPairSub T X Y s) (k : ι),
      (((twistPairComplex T X Y).cast h x).1 k).1 = (x.1 k).1 := by
    rintro X Y s _ rfl x k; rfl
  have hgd_zero : ∀ (X Y : DifferentialGradedModule.{0, 0, 0} A) (m : ℤ)
      (θ : GradedHomR X Y m), θ.1 = 0 → (gradedHomD m θ).1 = 0 := by
    intro X Y m θ hθ; rw [show θ = 0 from Subtype.ext hθ, map_zero]; rfl
  have hgd_eq : ∀ (X Y : DifferentialGradedModule.{0, 0, 0} A) {m₁ m₂ : ℤ} (h : m₁ = m₂)
      (θ₁ : GradedHomR X Y m₁) (θ₂ : GradedHomR X Y m₂), θ₁.1 = θ₂.1 →
      (gradedHomD m₂ θ₂).1 = (gradedHomD m₁ θ₁).1 := by
    rintro X Y m₁ _ rfl θ₁ θ₂ heq; rw [Subtype.ext heq]
  let mkSlice (X Y : DifferentialGradedModule.{0, 0, 0} A) (m : ℕ) (s : ℤ)
      (f : (k : ι) → wt k = m → GradedHomR X Y (s + T.deg k))
      (hf : ∀ k hk, envHomAct X Y (T.f k) (f k hk).1 = (f k hk).1) :
      twistPairSub T X Y s :=
    ⟨fun k ↦ if hk : wt k = m then f k hk else 0, fun k ↦ by
      dsimp only; split_ifs with hk
      · exact hf k hk
      · exact map_zero _⟩
  have hres := filt_five_lemma Φ (inF U W) (inF U' W')
    (fun m s x y hx hy k hk ↦ by change (x.1 k).1 - (y.1 k).1 = 0; rw [hx k hk, hy k hk, sub_self])
    (fun m s x y hx hy k hk ↦ by change (x.1 k).1 + (y.1 k).1 = 0; rw [hx k hk, hy k hk, add_zero])
    (fun _ _ _ _ ↦ rfl) (fun hle _ _ hx k hk ↦ hx k (lt_of_lt_of_le hk hle))
    (fun _ _ _ h _ hx k hk ↦ by rw [hcast_d]; exact hx k hk)
    (fun m s x y hx hy k hk ↦ by change (x.1 k).1 - (y.1 k).1 = 0; rw [hx k hk, hy k hk, sub_self])
    (fun _ _ _ _ ↦ rfl) (fun hle _ _ hx k hk ↦ hx k (lt_of_lt_of_le hk hle))
    (fun _ _ _ h _ hx k hk ↦ by rw [hcast_d]; exact hx k hk)
    (fun m s x hx k hk ↦ by rw [hΦ, show x.1 k = 0 from Subtype.ext (hx k hk), hφ_zero])
    N (fun _ x hx ↦ Subtype.ext (funext fun k ↦ Subtype.ext (hx k (hltN k))))
    (fun _ y hy ↦ Subtype.ext (funext fun k ↦ Subtype.ext (hy k (hltN k))))
    (fun m s y hy hdy ↦ by
      have hdeg : ∀ k : ι, s + T.deg k - 1 = s - 1 + T.deg k := fun _ ↦ by ring
      have hslice : ∀ (k : ι) (hk : wt k = m),
          ∃ (θ : GradedHomR U W (s + T.deg k)) (β : GradedHomR U' W' (s + T.deg k - 1)),
            envHomAct U W (T.f k) θ.1 = θ.1 ∧ (gradedHomD (s + T.deg k) θ).1 = 0 ∧
            envHomAct U' W' (T.f k) β.1 = β.1 ∧
            (gradedHomD (s + T.deg k - 1) β).1 = (φ k (s + T.deg k) θ).1 - (y.1 k).1 :=
        fun k hk ↦ hφ_surj k _ (y.1 k) (y.2 k)
          (by rw [← hinF_d U' W' m y hy k (le_of_eq hk)]; exact hdy k (by omega))
      choose a0 b0 ha0_i ha0_d hb0_i hb0_d using hslice
      let a := mkSlice U W m s a0 ha0_i
      let b0' (k : ι) (hk : wt k = m) : GradedHomR U' W' (s - 1 + T.deg k) :=
        ⟨(b0 k hk).1, fun a u hu ↦ W'.mem_grading_congr (by omega) ((b0 k hk).2 a u hu)⟩
      let b := mkSlice U' W' m (s - 1) b0' hb0_i
      have ha_m : inF U W m a := fun k hk ↦ by rw [show a.1 k = 0 from dite_eq_right (Nat.ne_of_lt hk)]; rfl
      have hb_m : inF U' W' m b := fun k hk ↦ by rw [show b.1 k = 0 from dite_eq_right (Nat.ne_of_lt hk)]; rfl
      refine ⟨a, b, ha_m, hb_m, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · rw [hinF_d U W m a ha_m k (Nat.lt_succ_iff.mp hk)]
        by_cases hkm : wt k = m
        · rw [show a.1 k = a0 k hkm from dite_eq_left hkm]; exact ha0_d k hkm
        · exact hgd_zero _ _ _ _ (by rw [show a.1 k = 0 from dite_eq_right hkm]; rfl)
      · change ((Φ.f s a).1 k).1 - (y.1 k).1 -
            (((twistPairComplex T U' W').cast (by omega)
              ((twistPairComplex T U' W').d (s - 1) b)).1 k).1 = 0
        rw [hcast_d, hinF_d U' W' m b hb_m k (Nat.lt_succ_iff.mp hk), hΦ]
        by_cases hkm : wt k = m
        · rw [show a.1 k = a0 k hkm from dite_eq_left hkm,
            show b.1 k = b0' k hkm from dite_eq_left hkm,
            hgd_eq U' W' (hdeg k) (b0 k hkm) (b0' k hkm) rfl, hb0_d k hkm, sub_self]
        · rw [show a.1 k = 0 from dite_eq_right hkm, hφ_zero, hy k (by omega),
            hgd_zero _ _ _ _ (by rw [show b.1 k = 0 from dite_eq_right hkm]; rfl),
            sub_self, sub_self])
    (fun m s x b hx hb hdx hdb ↦ by
      have hdeg : ∀ k : ι, s + T.deg k - 1 = s - 1 + T.deg k := fun _ ↦ by ring
      have hslice : ∀ (k : ι) (hk : wt k = m),
          ∃ γ : GradedHomR U W (s + T.deg k - 1),
            envHomAct U W (T.f k) γ.1 = γ.1 ∧
            (gradedHomD (s + T.deg k - 1) γ).1 = (x.1 k).1 := by
        intro k hk
        let bk : GradedHomR U' W' (s + T.deg k - 1) :=
          ⟨(b.1 k).1, fun a u hu ↦ W'.mem_grading_congr (by omega) ((b.1 k).2 a u hu)⟩
        refine hφ_inj k _ (x.1 k) bk (x.2 k)
          (by rw [← hinF_d U W m x hx k (le_of_eq hk)]; exact hdx k (by omega)) (b.2 k) ?_
        have h0 : (((twistPairComplex T U' W').cast (by omega : s - 1 + 1 = s)
            ((twistPairComplex T U' W').d (s - 1) b)).1 k).1 - ((Φ.f s x).1 k).1 = 0 :=
          hdb k (by omega)
        rw [hcast_d, hinF_d U' W' m b hb k (le_of_eq hk), hΦ, sub_eq_zero] at h0
        rw [hgd_eq U' W' (hdeg k).symm (b.1 k) bk rfl, h0]
      choose c0 hc0_i hc0_d using hslice
      let c0' (k : ι) (hk : wt k = m) : GradedHomR U W (s - 1 + T.deg k) :=
        ⟨(c0 k hk).1, fun a u hu ↦ W.mem_grading_congr (by omega) ((c0 k hk).2 a u hu)⟩
      let c := mkSlice U W m (s - 1) c0' hc0_i
      have hc_m : inF U W m c := fun k hk ↦ by rw [show c.1 k = 0 from dite_eq_right (Nat.ne_of_lt hk)]; rfl
      refine ⟨c, hc_m, fun k hk ↦ ?_⟩
      change (x.1 k).1 - (((twistPairComplex T U W).cast (by omega)
          ((twistPairComplex T U W).d (s - 1) c)).1 k).1 = 0
      rw [hcast_d, hinF_d U W m c hc_m k (Nat.lt_succ_iff.mp hk)]
      by_cases hkm : wt k = m
      · rw [show c.1 k = c0' k hkm from dite_eq_left hkm,
          hgd_eq U W (hdeg k) (c0 k hkm) (c0' k hkm) rfl, hc0_d k hkm, sub_self]
      · rw [hx k (by omega),
          hgd_zero _ _ _ _ (by rw [show c.1 k = 0 from dite_eq_right hkm]; rfl), sub_self])
  exact fun s ↦
    ⟨fun y hy ↦ by
      obtain ⟨x, b, _, _, hdx, hdb⟩ := (hres 0 s).1 y (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) hy
      exact ⟨x, hdx, b, hdb⟩,
     fun x hdx ⟨b, hdb⟩ ↦ by
      obtain ⟨c, _, hdc⟩ := (hres 0 s).2 x b (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
        (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) hdx hdb
      exact ⟨c, hdc⟩⟩

private lemma twistPairPost_qi {A : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {e : Fin n → A.A}
    (he_m : ∀ v, e v ∈ A.grading 0) (he_d : ∀ v, A.d (e v) = 0) (he_i : ∀ v, e v * e v = e v)
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    (vL vR : ι → Fin n) (hf : ∀ k, T.f k = pt A (e (vL k)) (e (vR k)))
    (wt : ι → ℕ) (hwt : ∀ j k, T.δ j k ≠ 0 → wt j < wt k)
    (U : DifferentialGradedModule.{0, 0, 0} A)
    {W W' : DifferentialGradedModule.{0, 0, 0} A} (g : W ⟶ W')
    (hinv : ∀ v, ∃ gv : idemCorner W' (e v) (he_m v) (he_d v) ⟶ idemCorner W (e v) (he_m v) (he_d v),
      Homotopic (idemCornerHom g (e v) (he_m v) (he_d v) ≫ gv) (𝟙 (idemCorner W (e v) (he_m v) (he_d v))) ∧
      Homotopic (gv ≫ idemCornerHom g (e v) (he_m v) (he_d v)) (𝟙 (idemCorner W' (e v) (he_m v) (he_d v)))) :
    IsQuasiIso (twistPairPost T U g) :=
  twistPairFilt_qi T wt hwt (twistPairPost T U g)
    (fun _ _ θ ↦ ⟨g.toFun.comp θ.1, fun a u hu ↦ g.map_grading _ _ (θ.2 a u hu)⟩)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ by ext; simp)
    (fun k ↦ by
      obtain ⟨gv, h1, h2⟩ := hinv (vR k); rw [hf k]
      exact (cornerPost_qi U g (he_m (vL k)) (he_d (vL k)) (he_m (vR k)) (he_d (vR k)) (he_i (vR k)) gv h1 h2).1)
    (fun k ↦ by
      obtain ⟨gv, h1, h2⟩ := hinv (vR k); rw [hf k]
      exact (cornerPost_qi U g (he_m (vL k)) (he_d (vL k)) (he_m (vR k)) (he_d (vR k)) (he_i (vR k)) gv h1 h2).2)

private lemma twistPairPre_qi {A : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {e : Fin n → A.A}
    (he_m : ∀ v, e v ∈ A.grading 0) (he_d : ∀ v, A.d (e v) = 0) (he_i : ∀ v, e v * e v = e v)
    {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data (E A) ι)
    (vL vR : ι → Fin n) (hf : ∀ k, T.f k = pt A (e (vL k)) (e (vR k)))
    (wt : ι → ℕ) (hwt : ∀ j k, T.δ j k ≠ 0 → wt j < wt k)
    {U U' : DifferentialGradedModule.{0, 0, 0} A} (f : U' ⟶ U)
    (W : DifferentialGradedModule.{0, 0, 0} A)
    (hinv : ∀ v, ∃ fv : idemCorner U (e v) (he_m v) (he_d v) ⟶ idemCorner U' (e v) (he_m v) (he_d v),
      Homotopic (idemCornerHom f (e v) (he_m v) (he_d v) ≫ fv) (𝟙 (idemCorner U' (e v) (he_m v) (he_d v))) ∧
      Homotopic (fv ≫ idemCornerHom f (e v) (he_m v) (he_d v)) (𝟙 (idemCorner U (e v) (he_m v) (he_d v)))) :
    IsQuasiIso (twistPairPre T f W) :=
  twistPairFilt_qi T wt hwt (twistPairPre T f W)
    (fun _ _ θ ↦ ⟨θ.1.comp f.toFun, fun a u hu ↦ θ.2 a _ (f.map_grading a u hu)⟩)
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ by ext; simp)
    (fun k ↦ by
      obtain ⟨fv, h1, h2⟩ := hinv (vL k); rw [hf k]
      exact (cornerPre_qi f W (he_m (vL k)) (he_d (vL k)) (he_i (vL k)) (he_m (vR k)) (he_i (vR k)) fv h1 h2).1)
    (fun k ↦ by
      obtain ⟨fv, h1, h2⟩ := hinv (vL k); rw [hf k]
      exact (cornerPre_qi f W (he_m (vL k)) (he_d (vL k)) (he_i (vL k)) (he_m (vR k)) (he_i (vR k)) fv h1 h2).2)

private lemma crossingKData_hwt (R : Type) [CommRing R] (j i : CrossingKIdx)
    (h : (crossingKData R).δ j i ≠ 0) : crossingKRank j < crossingKRank i :=
  p1ConeData_delta_rank R j i fun h0 ↦ h (by
    change (p1SliceEnv R).toLinearMap ((p1ConeData R).δ j i) = 0
    rw [h0, map_zero])

private lemma twistPair_d_vs_dRight {C B : DifferentialGradedAlgebra.{0, 0} R}
    (incl : C.Hom B) {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : TwistCol.Data (E C) ι)
    (U : DifferentialGradedModule.{0, 0, 0} C) (W : DifferentialGradedModule.{0, 0, 0} B)
    (s : ℤ) (θ : twistPairSub T U (restrictScalars incl W) s) (k : ι) {a : ℤ} {u : U.M}
    (hu : u ∈ U.grading a) :
    dRight U W ((θ.1 k).1.comp (modTw U (s + T.deg k))) u -
        (s.negOnePow : ℤ) • ∑ j, sandMap incl (s + T.deg j)
          ((θ.1 j).1.comp (modTw U (s + T.deg j))) (T.δ j k) u =
      ((a * (s + T.deg k + 1)).negOnePow : ℤ) •
        (((twistPairComplex T U (restrictScalars incl W)).d s θ).1 k).1 u := by
  let WC := restrictScalars incl W
  letI : Module C.Aᵐᵒᵖ U.M := U.rmodule
  letI : Module B.Aᵐᵒᵖ W.M := W.rmodule
  have h1 : dRight U W ((θ.1 k).1.comp (modTw U (s + T.deg k))) u =
      ((a * (s + T.deg k + 1)).negOnePow : ℤ) • (gradedHomD (s + T.deg k) (θ.1 k)).1 u := by
    rw [dRight_of_mem U W ((θ.1 k).1.comp (modTw U (s + T.deg k))) hu]
    change (a.negOnePow : ℤ) • (W.d (show W.M from (θ.1 k).1 (modTw U (s + T.deg k) u)) -
        (show W.M from (θ.1 k).1 (modTw U (s + T.deg k) (U.d u)))) = _
    rw [modTw_of_mem U (s + T.deg k) hu, modTw_of_mem U (s + T.deg k) (U.d_mem a u hu)]
    have hmz1 : (θ.1 k).1 ((((s + T.deg k) * a).negOnePow : ℤ) • u) =
        (((s + T.deg k) * a).negOnePow : ℤ) • (θ.1 k).1 u := map_zsmul _ _ _
    have hmz2 : (θ.1 k).1 ((((s + T.deg k) * (a + 1)).negOnePow : ℤ) • U.d u) =
        (((s + T.deg k) * (a + 1)).negOnePow : ℤ) • (θ.1 k).1 (U.d u) := map_zsmul _ _ _
    rw [hmz1, hmz2]
    change (a.negOnePow : ℤ) • (W.d ((((s + T.deg k) * a).negOnePow : ℤ) • (show W.M from (θ.1 k).1 u)) -
        (((s + T.deg k) * (a + 1)).negOnePow : ℤ) • (show W.M from (θ.1 k).1 (U.d u))) =
      ((a * (s + T.deg k + 1)).negOnePow : ℤ) •
        (W.d (show W.M from (θ.1 k).1 u) -
          ((s + T.deg k).negOnePow : ℤ) • (show W.M from (θ.1 k).1 (U.d u)))
    rw [map_zsmul, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 1
    · congr 1
      rw [← fte_negOnePow_add]; congr 1; ring
    · congr 1
      rw [← fte_negOnePow_add, ← fte_negOnePow_add]; congr 1; ring
  have h2 : ∀ j, sandMap incl (s + T.deg j) ((θ.1 j).1.comp (modTw U (s + T.deg j))) (T.δ j k) u =
      ((a * (s + T.deg k + 1)).negOnePow : ℤ) • envHomAct U WC (T.δ j k) (θ.1 j).1 u := by
    intro j
    let ε := T.δ j k
    have hε : ε ∈ (E C).grading (T.deg k - T.deg j + 1) := T.δ_mem j k
    change ε ∈ DifferentialGradedAlgebra.tensorProductGrading (oppAlgebra C) C (T.deg k - T.deg j + 1) at hε
    refine Submodule.span_induction
      (p := fun z _ ↦ sandMap incl (s + T.deg j) ((θ.1 j).1.comp (modTw U (s + T.deg j))) z u =
        ((a * (s + T.deg k + 1)).negOnePow : ℤ) • envHomAct U WC z (θ.1 j).1 u)
      ?_ (by simp [map_zero])
      (fun _ _ _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2, smul_add])
      (fun c _ _ h ↦ by simp only [map_smul, LinearMap.smul_apply, h, smul_comm c]) hε
    rintro _ ⟨p, q, r', t, hr', ht, hpq, rfl⟩
    obtain ⟨r, rfl⟩ := (lo C).surjective r'
    have hr : r ∈ C.grading p := by
      have := ((opposite R C).mem_grading_iff p (lo C r)).mp hr'
      rwa [equiv_lo] at this
    change sandMap incl (s + T.deg j) ((θ.1 j).1.comp (modTw U (s + T.deg j))) (pt C r t) u =
      ((a * (s + T.deg k + 1)).negOnePow : ℤ) • envHomAct U WC (pt C r t) (θ.1 j).1 u
    rw [sandMap_pt_of_mem incl (s + T.deg j) _ hr t u, envHomAct_pt U WC hr ht _ hu]
    have hru : op r • u ∈ U.grading (a + p) := U.smul_mem a p u r hu hr
    change ((p * (s + T.deg j)).negOnePow : ℤ) •
        (op (incl.toAlgebraHom t) • (show W.M from (θ.1 j).1 (modTw U (s + T.deg j) (op r • u)))) =
      ((a * (s + T.deg k + 1)).negOnePow : ℤ) •
        (((p + q) * a).negOnePow : ℤ) • (op (incl.toAlgebraHom t) • (show W.M from (θ.1 j).1 (op r • u)))
    rw [modTw_of_mem U (s + T.deg j) hru]
    have hmz : (θ.1 j).1 ((((s + T.deg j) * (a + p)).negOnePow : ℤ) • (op r • u)) =
        (((s + T.deg j) * (a + p)).negOnePow : ℤ) • (θ.1 j).1 (op r • u) := map_zsmul _ _ _
    rw [hmz, smul_comm (op (incl.toAlgebraHom t)) (((s + T.deg j) * (a + p)).negOnePow : ℤ)
        (show W.M from (θ.1 j).1 (op r • u)), smul_smul, smul_smul]
    congr 1
    rw [← fte_negOnePow_add, ← fte_negOnePow_add]
    exact negOnePow_val_eq_of_even_sub ⟨p * (s + T.deg j) + a * T.deg j - a * (T.deg k + 1), by
      rw [hpq]; ring⟩
  rw [h1]
  simp only [Finset.sum_apply, h2, ← Finset.smul_sum, smul_comm (s.negOnePow : ℤ), ← smul_sub]
  congr 1
  change (gradedHomD (s + T.deg k) (θ.1 k)).1 u -
      (s.negOnePow : ℤ) • ∑ j, envHomAct U WC (T.δ j k) (θ.1 j).1 u =
    (gradedHomD (s + T.deg k) (θ.1 k)).1 u -
      (s.negOnePow : ℤ) • (∑ j, envHomAct U WC (T.δ j k) (θ.1 j).1) u
  rw [LinearMap.sum_apply]

private lemma envAct_comm_u {C B : DifferentialGradedAlgebra.{0, 0} R}
    (incl : C.Hom B) {Q M : DifferentialGradedModule.{0, 0, 0} B}
    (u : restrictScalars incl Q ⟶ restrictScalars incl M)
    (d : ℤ) (g : B.A) (δ0 : (restrictScalars incl Q).M →ₗ[R] M.M)
    (hδ0 : ∀ q : Q.M, letI := Q.rmodule; letI := M.rmodule;
      δ0 q = op g • (show M.M from u.toFun q) - (show M.M from u.toFun (op g • q)))
    (ε : (E C).A) (q : Q.M) :
    letI : Module B.Aᵐᵒᵖ Q.M := Q.rmodule
    letI : Module B.Aᵐᵒᵖ M.M := M.rmodule
    op (envAct B d g ((envMap incl).toAlgebraHom ε)) • (show M.M from u.toFun q) -
        (show M.M from u.toFun (op (envAct B d g ((envMap incl).toAlgebraHom ε)) • q)) =
      sandMap incl (M := restrictScalars incl Q) (N := M) d δ0 ε q := by
  letI : Module B.Aᵐᵒᵖ Q.M := Q.rmodule
  letI : Module B.Aᵐᵒᵖ M.M := M.rmodule
  induction ε using Env.induction_pt C with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h₁ h₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, ← h₁, ← h₂, MulOpposite.op_add, add_smul,
      add_smul]
    have hmu : (show M.M from u.toFun (op (envAct B d g ((envMap incl).toAlgebraHom u₁)) • q +
          op (envAct B d g ((envMap incl).toAlgebraHom u₂)) • q)) =
        (show M.M from u.toFun (op (envAct B d g ((envMap incl).toAlgebraHom u₁)) • q)) +
          (show M.M from u.toFun (op (envAct B d g ((envMap incl).toAlgebraHom u₂)) • q)) :=
      map_add u.toFun _ _
    rw [hmu]; abel
  | hpt p _ r t hr _ =>
    rw [envMap_pt, envAct_pt_of_mem B d g (incl.map_grading p r hr) (incl.toAlgebraHom t),
      sandMap_pt_of_mem incl d δ0 hr t q]
    have hur : u.toFun (op (incl.toAlgebraHom r) • q) = op (incl.toAlgebraHom r) • (show M.M from u.toFun q) :=
      u.map_smul q r
    have hut : ∀ x : Q.M, (show M.M from u.toFun (op (incl.toAlgebraHom t) • x)) =
        op (incl.toAlgebraHom t) • (show M.M from u.toFun x) := fun x ↦ u.map_smul x t
    rw [show δ0 (op r • (show (restrictScalars incl Q).M from q)) =
        op g • (show M.M from u.toFun (op (incl.toAlgebraHom r) • q)) -
          (show M.M from u.toFun (op g • op (incl.toAlgebraHom r) • q)) from hδ0 _]
    simp only [MulOpposite.op_smul, MulOpposite.op_mul, smul_assoc, mul_smul,
      map_zsmul, smul_sub, hut, hur, smul_comm (op (incl.toAlgebraHom t)) ((p * d).negOnePow : ℤ)]

end TwistPairQI

set_option maxHeartbeats 800000 in
private lemma sqz_unique_of_exact_zero {R : Type} [CommRing R] (C : FiniteDirectedDGA R)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C.toDGA C.idem ι)
    (hsq : ∀ i j (c : C.toDGA.A), C.idem (F_C.vR i) * c * C.idem (F_C.vL j) = 0)
    (d : SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)))
    (hd_fst : ∀ x, (d x).fst =
      C.toDGA.d x.fst + ∑ i, envAct C.toDGA (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
    (hd_sq : d.comp d = 0)
    (hd_mem : ∀ m x, x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      d x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) (m + 1))
    (hd_leib : ∀ m p x y,
      x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      y ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) p →
      d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y))
    (Q M : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib))
    (u : restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) Q ⟶
      restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M)
    (hu_qi : IsIso ((toDerivedCategory' C.toDGA).map u))
    (hex_QM : ExactAt (twistPairComplex F_C.K
      (restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) Q)
      (restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M)) 0) :
    Nonempty ((toDerivedCategory' (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)).obj Q ≅
      (toDerivedCategory' (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)).obj M) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let QC := restrictScalars incl Q
  let MC := restrictScalars incl M
  letI : Module B.Aᵐᵒᵖ Q.M := Q.rmodule
  letI : Module B.Aᵐᵒᵖ M.M := M.rmodule
  letI : Module B.Aᵐᵒᵖ (restrictScalars incl Q).M := Q.rmodule
  letI : Module B.Aᵐᵒᵖ (restrictScalars incl M).M := M.rmodule
  letI : IsScalarTower R B.Aᵐᵒᵖ Q.M := Q.isScalarTower
  letI : IsScalarTower R B.Aᵐᵒᵖ M.M := M.isScalarTower
  let gQ (i : ι) : B.A := ⟨0, TwistCol.gen F_C.K i⟩
  have hgQ_m : ∀ i, gQ i ∈ B.grading (F_C.K.deg i) := fun i ↦
    ⟨Submodule.zero_mem _, (TwistCol.basis F_C.K).gen_mem i⟩
  have hgQ_L : ∀ i, incl.toAlgebraHom (C.idem (F_C.vL i)) * gQ i = gQ i :=
    sqz_gen_left C.idem_deg0 C.idem_self F_C
  have hgQ_R : ∀ i, gQ i * incl.toAlgebraHom (C.idem (F_C.vR i)) = gQ i :=
    sqz_gen_right C.idem_deg0 C.idem_self F_C
  let δ0 (i : ι) : QC.M →ₗ[R] MC.M :=
    { toFun := fun (q : Q.M) ↦ op (gQ i) • (show M.M from u.toFun q) - (show M.M from u.toFun (op (gQ i) • q))
      map_add' := fun (x y : Q.M) ↦ by
        change op (gQ i) • (show M.M from u.toFun (x + y)) - (show M.M from u.toFun (op (gQ i) • (x + y))) =
          (op (gQ i) • (show M.M from u.toFun x) - (show M.M from u.toFun (op (gQ i) • x))) +
            (op (gQ i) • (show M.M from u.toFun y) - (show M.M from u.toFun (op (gQ i) • y)))
        have h1 : (show M.M from u.toFun (x + y)) = (show M.M from u.toFun x) + (show M.M from u.toFun y) := map_add u.toFun x y
        have h2 : (show M.M from u.toFun (op (gQ i) • (x + y))) =
            (show M.M from u.toFun (op (gQ i) • x)) + (show M.M from u.toFun (op (gQ i) • y)) := by
          rw [smul_add]; exact map_add u.toFun _ _
        rw [h1, h2, smul_add]; abel
      map_smul' := fun r (q : Q.M) ↦ by
        change op (gQ i) • (show M.M from u.toFun (r • q)) - (show M.M from u.toFun (op (gQ i) • (r • q))) =
          r • (op (gQ i) • (show M.M from u.toFun q) - (show M.M from u.toFun (op (gQ i) • q)))
        have h1 : (show M.M from u.toFun (r • q)) = r • (show M.M from u.toFun q) := map_smul u.toFun r q
        have h2 : (show M.M from u.toFun (op (gQ i) • (r • q))) = r • (show M.M from u.toFun (op (gQ i) • q)) := by
          rw [smul_comm (op (gQ i)) r q]; exact map_smul u.toFun r _
        rw [h1, h2, smul_comm (op (gQ i)) r (show M.M from u.toFun q), smul_sub] }
  have hu_smul : ∀ (x : Q.M) (c : C.toDGA.A),
      (show M.M from u.toFun (op (incl.toAlgebraHom c) • x)) = op (incl.toAlgebraHom c) • (show M.M from u.toFun x) :=
    fun x c ↦ u.map_smul x c
  let Δ : twistPairSub F_C.K QC MC 0 :=
    ⟨fun i ↦
      ⟨(δ0 i).comp (modTw QC (F_C.K.deg i)), fun a q hq ↦ by
        rw [zero_add]
        have hmt : modTw QC (F_C.K.deg i) q ∈ QC.grading a := by
          rw [modTw_of_mem QC _ hq]; exact zsmul_mem hq _
        exact sub_mem (M.smul_mem a _ _ _ (u.map_grading a _ hmt) (hgQ_m i))
          (u.map_grading _ _ (Q.smul_mem a _ _ _ hmt (hgQ_m i)))⟩,
     fun i ↦ by
      rw [show F_C.K.f i = pt C.toDGA (C.idem (F_C.vL i)) (C.idem (F_C.vR i)) from F_C.f_eq i]
      ext q
      rw [envHomAct_pt_deg0 QC MC (C.idem_deg0 _) (C.idem_deg0 _)]
      induction q using DirectSum.Decomposition.inductionOn QC.grading with
      | zero => simp [map_zero, smul_zero]
      | add _ _ h1 h2 => simp only [smul_add, map_add, LinearMap.comp_apply] at h1 h2 ⊢; rw [h1, h2]
      | @homogeneous a q =>
        have hqe : op (C.idem (F_C.vL i)) • q.1 ∈ QC.grading a := by
          simpa using QC.smul_mem a 0 q.1 _ q.2 (C.idem_deg0 _)
        simp only [LinearMap.comp_apply, modTw_of_mem QC (F_C.K.deg i) q.2,
          modTw_of_mem QC (F_C.K.deg i) hqe, map_zsmul]
        rw [smul_comm (op (C.idem (F_C.vR i))) ((F_C.K.deg i * a).negOnePow : ℤ)]
        refine congrArg (((F_C.K.deg i * a).negOnePow : ℤ) • ·) ?_
        change op (incl.toAlgebraHom (C.idem (F_C.vR i))) •
            (op (gQ i) • (show M.M from u.toFun (op (incl.toAlgebraHom (C.idem (F_C.vL i))) • q.1)) -
              (show M.M from u.toFun (op (gQ i) • op (incl.toAlgebraHom (C.idem (F_C.vL i))) • q.1))) =
          op (gQ i) • (show M.M from u.toFun q.1) - (show M.M from u.toFun (op (gQ i) • q.1))
        rw [smul_sub, ← mul_smul, ← MulOpposite.op_mul, hgQ_R, hu_smul q.1 (C.idem (F_C.vL i)),
          ← mul_smul, ← MulOpposite.op_mul, hgQ_L, ← hu_smul _ (C.idem (F_C.vR i)),
          ← mul_smul, ← MulOpposite.op_mul, ← mul_smul, ← MulOpposite.op_mul, hgQ_R, hgQ_L]⟩
  have hΔ_cl : (twistPairComplex F_C.K QC MC).d 0 Δ = 0 := by
    refine Subtype.ext (funext fun i ↦ Subtype.ext (LinearMap.ext fun q ↦ ?_))
    induction q using DirectSum.Decomposition.inductionOn QC.grading with
    | zero => simp [map_zero]
    | add _ _ h1 h2 => simp only [map_add] at h1 h2 ⊢; rw [h1, h2]
    | @homogeneous a q =>
      have hsign := twistPair_d_vs_dRight incl F_C.K QC M 0 Δ i q.2
      have hcomp_id : (Δ.1 i).1.comp (modTw QC (0 + F_C.K.deg i)) = δ0 i := by
        ext x
        induction x using DirectSum.Decomposition.inductionOn QC.grading with
        | zero => simp
        | add _ _ h1 h2 => simp only [map_add, LinearMap.comp_apply] at h1 h2 ⊢; rw [h1, h2]
        | @homogeneous b x =>
          simp only [Δ, LinearMap.comp_apply, zero_add, modTw_of_mem QC (F_C.K.deg i) x.2,
            map_zsmul, smul_smul, fte_negOnePow_sq, one_zsmul]
      have hcomp_id_all : ∀ j, ((Δ.1 j).1.comp (modTw QC (0 + F_C.K.deg j))) = δ0 j := fun j ↦ by
        ext x
        induction x using DirectSum.Decomposition.inductionOn QC.grading with
        | zero => simp
        | add _ _ h1 h2 => simp only [map_add, LinearMap.comp_apply] at h1 h2 ⊢; rw [h1, h2]
        | @homogeneous b x =>
          simp only [Δ, LinearMap.comp_apply, zero_add, modTw_of_mem QC (F_C.K.deg j) x.2,
            map_zsmul, smul_smul, fte_negOnePow_sq, one_zsmul]
      have hzero : dRight QC M (δ0 i) q.1 -
          ∑ j, sandMap incl (F_C.K.deg j) (δ0 j) (F_C.K.δ j i) q.1 = 0 := by
        rw [dRight_of_mem QC M _ q.2]
        have huq : (show M.M from u.toFun q.1) ∈ M.grading a := u.map_grading a q.1 q.2
        have hM_leib := M.leibniz a (F_C.K.deg i) (show M.M from u.toFun q.1) (gQ i) huq (hgQ_m i)
        have hQ_leib := Q.leibniz a (F_C.K.deg i) q.1 (gQ i) q.2 (hgQ_m i)
        have hud : (show M.M from u.toFun (Q.d q.1)) = M.d (show M.M from u.toFun q.1) := LinearMap.congr_fun u.map_d q.1
        have hudg : (show M.M from u.toFun (Q.d (op (gQ i) • q.1))) = M.d (show M.M from u.toFun (op (gQ i) • q.1)) :=
          LinearMap.congr_fun u.map_d _
        have hstep : (a.negOnePow : ℤ) • (M.d (show M.M from δ0 i q.1) - (show M.M from δ0 i (QC.d q.1))) =
            op (B.d (gQ i)) • (show M.M from u.toFun q.1) - (show M.M from u.toFun (op (B.d (gQ i)) • q.1)) := by
          change (a.negOnePow : ℤ) • ((M.d (op (gQ i) • (show M.M from u.toFun q.1) - (show M.M from u.toFun (op (gQ i) • q.1)))) -
              (op (gQ i) • (show M.M from u.toFun (Q.d q.1)) - (show M.M from u.toFun (op (gQ i) • Q.d q.1)))) = _
          rw [map_sub, ← hudg, hM_leib, hQ_leib, map_add, map_zsmul, hud]
          rw [show (op (gQ i) • M.d (show M.M from u.toFun q.1) + (a.negOnePow : ℤ) • (op (B.d (gQ i)) • (show M.M from u.toFun q.1)) -
              ((show M.M from u.toFun (op (gQ i) • Q.d q.1)) + (a.negOnePow : ℤ) • (show M.M from u.toFun (op (B.d (gQ i)) • q.1)))) -
              (op (gQ i) • M.d (show M.M from u.toFun q.1) - (show M.M from u.toFun (op (gQ i) • Q.d q.1))) =
              (a.negOnePow : ℤ) • (op (B.d (gQ i)) • (show M.M from u.toFun q.1) - (show M.M from u.toFun (op (B.d (gQ i)) • q.1))) by
            rw [smul_sub]; abel]
          rw [smul_smul, fte_negOnePow_sq, one_zsmul]
        change (a.negOnePow : ℤ) • (M.d (show M.M from δ0 i q.1) - (show M.M from δ0 i (QC.d q.1))) -
          ∑ j, sandMap incl (F_C.K.deg j) (δ0 j) (F_C.K.δ j i) q.1 = 0
        rw [hstep, sqz_d_gen_eq C.idem_deg0 F_C d hd_fst hd_snd hd_sq hd_mem hd_leib i]
        have hea : ∀ (d : ℤ) (g : B.A) (ε : (E C.toDGA).A),
            envActAlong C.toDGA incl.toAlgebraHom d g ε =
              envAct B d g ((envMap incl).toAlgebraHom ε) := by
          intro d' g' ε
          induction ε using Env.induction_pt C.toDGA with
          | h0 => simp [map_zero]
          | hadd _ _ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
          | hpt p _ r t hr _ =>
            rw [envMap_pt, envActAlong_pt_of_mem C.toDGA incl.toAlgebraHom d' g' hr t,
              envAct_pt_of_mem B d' g' (incl.map_grading p r hr) (incl.toAlgebraHom t)]
        have hsum_hea : ∑ j : ι,
            envActAlong C.toDGA incl.toAlgebraHom (F_C.K.deg j) ⟨0, TwistCol.gen F_C.K j⟩ (F_C.K.δ j i) =
            ∑ j : ι, envAct B (F_C.K.deg j) (gQ j) ((envMap incl).toAlgebraHom (F_C.K.δ j i)) :=
          Finset.sum_congr rfl fun j _ ↦ hea (F_C.K.deg j) (gQ j) (F_C.K.δ j i)
        change op (incl.toAlgebraHom (F_C.ω i) +
            ∑ j : ι, envActAlong C.toDGA incl.toAlgebraHom (F_C.K.deg j) ⟨0, TwistCol.gen F_C.K j⟩ (F_C.K.δ j i)) •
            (show M.M from u.toFun q.1) -
          (show M.M from u.toFun (op (incl.toAlgebraHom (F_C.ω i) +
            ∑ j : ι, envActAlong C.toDGA incl.toAlgebraHom (F_C.K.deg j) ⟨0, TwistCol.gen F_C.K j⟩ (F_C.K.δ j i)) • q.1)) -
          ∑ j, sandMap incl (F_C.K.deg j) (δ0 j) (F_C.K.δ j i) q.1 = 0
        rw [hsum_hea]
        simp only [MulOpposite.op_add, add_smul, Finset.op_sum, Finset.sum_smul]
        have huω : (show M.M from u.toFun (op (incl.toAlgebraHom (F_C.ω i)) • q.1)) =
            op (incl.toAlgebraHom (F_C.ω i)) • (show M.M from u.toFun q.1) := hu_smul q.1 (F_C.ω i)
        have hC : (show M.M from u.toFun (op (incl.toAlgebraHom (F_C.ω i)) • q.1 +
              ∑ j, op (envAct B (F_C.K.deg j) (gQ j) ((envMap incl).toAlgebraHom (F_C.K.δ j i))) • q.1)) =
            op (incl.toAlgebraHom (F_C.ω i)) • (show M.M from u.toFun q.1) +
              ∑ j, (show M.M from u.toFun (op (envAct B (F_C.K.deg j) (gQ j) ((envMap incl).toAlgebraHom (F_C.K.δ j i))) • q.1)) :=
          (map_add u.toFun _ _).trans (congrArg₂ (· + ·) huω (map_sum u.toFun _ _))
        have hsum_eq : ∀ j, op (envAct B (F_C.K.deg j) (gQ j) ((envMap incl).toAlgebraHom (F_C.K.δ j i))) • (show M.M from u.toFun q.1) -
              (show M.M from u.toFun (op (envAct B (F_C.K.deg j) (gQ j) ((envMap incl).toAlgebraHom (F_C.K.δ j i))) • q.1)) =
            sandMap incl (F_C.K.deg j) (δ0 j) (F_C.K.δ j i) q.1 :=
          fun j ↦ envAct_comm_u incl u (F_C.K.deg j) (gQ j) (δ0 j) (fun _ ↦ rfl) (F_C.K.δ j i) q.1
        refine sub_eq_zero.mpr (Eq.trans ?_ (Finset.sum_congr rfl fun j _ ↦ hsum_eq j))
        rw [Finset.sum_sub_distrib]
        exact (congrArg₂ (· - ·) rfl hC).trans (add_sub_add_left_eq_sub _ _ _)
      have hsc : ((a * (0 + F_C.K.deg i + 1)).negOnePow : ℤ) •
          (((twistPairComplex F_C.K QC MC).d 0 Δ).1 i).1 q.1 = 0 := by
        rw [← hsign, hcomp_id, Int.negOnePow_zero, Units.val_one, one_zsmul]
        rw [show ∑ j, sandMap incl (0 + F_C.K.deg j) ((Δ.1 j).1.comp (modTw QC (0 + F_C.K.deg j))) (F_C.K.δ j i) q.1 =
            ∑ j, sandMap incl (F_C.K.deg j) (δ0 j) (F_C.K.δ j i) q.1 from
          Finset.sum_congr rfl fun j _ ↦ by
            rw [hcomp_id_all j]; simp only [zero_add]]
        exact hzero
      have := congrArg (((a * (0 + F_C.K.deg i + 1)).negOnePow : ℤ) • ·) hsc
      rwa [smul_smul, fte_negOnePow_sq, one_zsmul, smul_zero] at this
  -- Extract degree -1 bounding cochain and convert to `h : ι → QC.M →ₗ[R] M.M`
  obtain ⟨f, hf_eq⟩ := hex_QM Δ hΔ_cl
  let h (i : ι) : QC.M →ₗ[R] M.M := (f.1 i).1.comp (modTw QC (-1 + F_C.K.deg i))
  have hh_mem : ∀ i p q, q ∈ QC.grading p → h i q ∈ M.grading (p + (F_C.K.deg i - 1)) :=
    fun i p q hq ↦ M.mem_grading_congr (by omega)
      ((f.1 i).2 p _ (by rw [modTw_of_mem QC _ hq]; exact zsmul_mem hq _))
  have hh_L : ∀ i q, h i (op (C.idem (F_C.vL i)) • q) = h i q := by
    intro i q
    have hfi := f.2 i
    rw [show F_C.K.f i = pt C.toDGA (C.idem (F_C.vL i)) (C.idem (F_C.vR i)) from F_C.f_eq i] at hfi
    have hfu : ∀ x, op (C.idem (F_C.vR i)) • (f.1 i).1 (op (C.idem (F_C.vL i)) • x) = (f.1 i).1 x :=
      fun x ↦ (envHomAct_pt_deg0 QC MC (C.idem_deg0 _) (C.idem_deg0 _) (f.1 i).1 x).symm.trans
        (LinearMap.congr_fun hfi x)
    have hfR : ∀ x, op (C.idem (F_C.vR i)) • (f.1 i).1 x = (f.1 i).1 x := fun x ↦ by
      rw [← hfu x, ← mul_smul, ← op_mul, C.idem_self]
    have hfL : ∀ x, (f.1 i).1 (op (C.idem (F_C.vL i)) • x) = (f.1 i).1 x := fun x ↦ by
      have := hfu x; rwa [hfR] at this
    induction q using DirectSum.Decomposition.inductionOn QC.grading with
    | zero => simp [smul_zero]
    | add _ _ h1 h2 => simp only [smul_add, map_add] at h1 h2 ⊢; rw [h1, h2]
    | @homogeneous a q =>
      have hqe : op (C.idem (F_C.vL i)) • q.1 ∈ QC.grading a := by
        simpa using QC.smul_mem a 0 q.1 _ q.2 (C.idem_deg0 _)
      change (f.1 i).1 (modTw QC (-1 + F_C.K.deg i) (op (C.idem (F_C.vL i)) • q.1)) =
        (f.1 i).1 (modTw QC (-1 + F_C.K.deg i) q.1)
      rw [modTw_of_mem QC (-1 + F_C.K.deg i) q.2, modTw_of_mem QC (-1 + F_C.K.deg i) hqe,
        map_zsmul, map_zsmul, hfL]
  have hh_R : ∀ i q, op (incl.toAlgebraHom (C.idem (F_C.vR i))) • h i q = h i q := by
    intro i q
    have hfi := f.2 i
    rw [show F_C.K.f i = pt C.toDGA (C.idem (F_C.vL i)) (C.idem (F_C.vR i)) from F_C.f_eq i] at hfi
    have hfu : ∀ x, op (incl.toAlgebraHom (C.idem (F_C.vR i))) • (show M.M from (f.1 i).1 (op (C.idem (F_C.vL i)) • x)) =
        (show M.M from (f.1 i).1 x) :=
      fun x ↦ (envHomAct_pt_deg0 QC MC (C.idem_deg0 _) (C.idem_deg0 _) (f.1 i).1 x).symm.trans
        (LinearMap.congr_fun hfi x)
    change op (incl.toAlgebraHom (C.idem (F_C.vR i))) • (show M.M from (f.1 i).1 (modTw QC (-1 + F_C.K.deg i) q)) = _
    exact (congrArg (fun x ↦ op (incl.toAlgebraHom (C.idem (F_C.vR i))) • x)
        (hfu (modTw QC (-1 + F_C.K.deg i) q)).symm).trans
      (by rw [← mul_smul, ← MulOpposite.op_mul, ← map_mul, C.idem_self]; exact hfu _)
  let f' : twistPairSub F_C.K QC (restrictScalars incl M) (-1) := f
  have hh_eq : ∀ i, dRight QC M (h i) + ∑ j, sandMap incl (F_C.K.deg j - 1) (h j) (F_C.K.δ j i) =
      δ0 i := by
    intro i; ext q
    induction q using DirectSum.Decomposition.inductionOn QC.grading with
    | zero => simp [map_zero]
    | add _ _ h1 h2 => simp only [map_add, LinearMap.add_apply] at h1 h2 ⊢; rw [h1, h2]
    | @homogeneous a q =>
      have hsign := twistPair_d_vs_dRight incl F_C.K QC M (-1) f' i q.2
      have hsign' : dRight QC M (h i) q.1 + ∑ j, sandMap incl (-1 + F_C.K.deg j) (h j) (F_C.K.δ j i) q.1 =
          ((a * F_C.K.deg i).negOnePow : ℤ) •
            (((twistPairComplex F_C.K QC MC).d (-1) f').1 i).1 q.1 := by
        rw [show ((-1 : ℤ).negOnePow : ℤ) = -1 from rfl, neg_smul, one_zsmul, sub_neg_eq_add] at hsign
        rwa [show (-1 : ℤ) + F_C.K.deg i + 1 = F_C.K.deg i from by ring] at hsign
      have hcast_f : (((twistPairComplex F_C.K QC MC).d (-1) f').1 i).1 = (Δ.1 i).1 :=
        congrArg (fun x ↦ (x.1 i).1) hf_eq
      have hLHS : (dRight QC M (h i) + ∑ j, sandMap incl (F_C.K.deg j - 1) (h j) (F_C.K.δ j i)) q.1 =
          dRight QC M (h i) q.1 + ∑ j, sandMap incl (-1 + F_C.K.deg j) (h j) (F_C.K.δ j i) q.1 := by
        simp only [LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_apply]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
          rw [show F_C.K.deg j - 1 = -1 + F_C.K.deg j from by ring]
      rw [hLHS, hsign', hcast_f]
      simp only [Δ, LinearMap.comp_apply, modTw_of_mem QC (F_C.K.deg i) q.2,
        map_zsmul, smul_smul, mul_comm (F_C.K.deg i) a, fte_negOnePow_sq, one_zsmul]
      rfl
  -- Assemble strict B-module quasi-isomorphism `Φ : coneModule (indSqzAlpha Q) ⟶ M`
  let uBar := indSqzLift C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib u
  let Hlin := teEval C.idem_deg0 C.idem_d C.idem_self F_C incl QC (N := M)
    (fun i ↦ (h i).comp (fdParity QC))
  have hHaux := teHomOfFamily_aux C.idem_deg0 C.idem_d C.idem_self F_C incl QC (N := M)
    (fun i ↦ (h i).comp (fdParity QC)) (-1)
    (fun i p q hq ↦ M.mem_grading_congr (by omega) (hh_mem i p _ (fdParity_mem QC hq)))
    (fun i q ↦ by
      induction q using DirectSum.Decomposition.inductionOn QC.grading with
      | zero => simp [smul_zero]
      | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
      | @homogeneous p q =>
        have hq' : op (C.idem (F_C.vL i)) • q.1 ∈ QC.grading p := by
          simpa using QC.smul_mem p 0 q.1 _ q.2 (C.idem_deg0 _)
        change h i (fdParity QC (op (C.idem (F_C.vL i)) • q.1)) = h i (fdParity QC q.1)
        rw [fdParity_of_mem QC q.2, fdParity_of_mem QC hq', map_zsmul, map_zsmul, hh_L])
    (fun i q ↦ hh_R i _)
  let αQ := indSqzAlpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Q
  letI : Module B.Aᵐᵒᵖ (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).M :=
    (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).rmodule
  letI : Module B.Aᵐᵒᵖ (twistExtMod C.idem_deg0 C.idem_d C.idem_self F_C incl QC).M :=
    (twistExtMod C.idem_deg0 C.idem_d C.idem_self F_C incl QC).rmodule
  let Φ : coneModule αQ ⟶ M :=
    { toFun := uBar.toFun.comp (LinearMap.fst R _ _) - Hlin.comp (LinearMap.snd R _ _)
      map_smul := fun ⟨l, k⟩ b ↦ by
        change uBar.toFun (op b • l) - Hlin (op b • k) = op b • (uBar.toFun l - Hlin k)
        rw [uBar.map_smul, teEval_smul, smul_sub]
      map_grading := fun p ⟨l, k⟩ hlk ↦
        sub_mem (uBar.map_grading p l ((coneGrading_mem p _).mp hlk).1)
          (M.mem_grading_congr (by omega) (hHaux.1 (p + 1) k ((coneGrading_mem p _).mp hlk).2))
      map_d := LinearMap.ext fun ⟨l, k⟩ ↦ by
        change uBar.toFun ((indSqzMod _ _ _ _ _ _ _ _ _ _ _ QC).d l + αQ.toFun k) -
            Hlin (-(twistExtMod _ _ _ _ _ QC).d k) = M.d (uBar.toFun l - Hlin k)
        rw [map_add, map_neg, sub_neg_eq_add, map_sub,
          show uBar.toFun ((indSqzMod _ _ _ _ _ _ _ _ _ _ _ QC).d l) = M.d (uBar.toFun l) from
            LinearMap.congr_fun uBar.map_d l]
        have hα_u : uBar.toFun (αQ.toFun k) = -(M.d (Hlin k) + Hlin ((twistExtMod _ _ _ _ _ QC).d k)) := by
          rw [teEval_homotopy_eq C.idem_deg0 C.idem_d C.idem_self F_C incl QC (N := M) h hh_mem hh_L hh_R k]
          induction k using te_induction C.idem_deg0 C.idem_d C.idem_self F_C incl QC with
          | h0 => simp
          | hadd _ _ h1 h2 => rw [map_add, map_add, map_add, neg_add, h1, h2]
          | hsingle i mv yv =>
            dsimp only [αQ, indSqzAlpha, teHomOfFamily]
            rw [teEval_single, uBar.map_smul, teEval_single, ← smul_neg]
            congr 1
            rw [hh_eq i]
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, δ0]
            rw [map_sub, uBar.map_smul]
            have hu0 : ∀ x : QC.M, uBar.toFun (x, 0) = u.toFun x :=
              indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib u.toFun
            change uBar.toFun (op (gQ i) • (mv.1 : Q.M), 0) -
                op (gQ i) • uBar.toFun ((mv.1 : Q.M), 0) =
              -(op (gQ i) • u.toFun mv.1 - u.toFun (op (gQ i) • (mv.1 : Q.M)))
            rw [hu0, hu0, neg_sub]
        rw [hα_u]; abel }
  let qQ := coneToQuotHom αQ
    (indSqzAug C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Q)
    (indSqzAug_comp_alpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Q)
  haveI hqQ_qi : IsIso ((toDerivedCategory' B).map qQ) :=
    indSqz_coneToQuot_isIso C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Q
  let σ : restrictScalars (baseHom B) Q ⟶ restrictScalars (baseHom B) (coneModule αQ) :=
    { toFun := { toFun := fun q ↦ ((q, 0), 0), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun (q : Q.M) (r : R) ↦ by
        change ((op (algebraMap R B.A r) • q, 0), 0) =
          (op (algebraMap R B.A r) • (show (indSqzMod _ _ _ _ _ _ _ _ _ _ _ QC).M from (q, 0)),
           op (algebraMap R B.A r) • (0 : (twistExtMod _ _ _ _ _ QC).M))
        rw [op_algebraMap_smul Q r q, op_algebraMap_smul (indSqzMod _ _ _ _ _ _ _ _ _ _ _ QC) r (q, 0),
          smul_zero]
        exact Prod.ext (Prod.ext rfl (smul_zero r).symm) rfl
      map_grading := fun p q hq ↦ ⟨⟨hq, Submodule.zero_mem _⟩, Submodule.zero_mem _⟩
      map_d := LinearMap.ext fun q ↦ Prod.ext
        (by
          change (Q.d q, 0) = (indSqzMod _ _ _ _ _ _ _ _ _ _ _ QC).d (q, 0) + αQ.toFun 0
          rw [map_zero, add_zero]
          exact LinearMap.congr_fun
            (indSqzUnit C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).map_d q)
        (by change (0 : _) = -((twistExtMod _ _ _ _ _ QC).d 0); rw [map_zero, neg_zero]) }
  have hσ_q : σ ≫ (restrictScalarsFunctor (baseHom B)).map qQ = 𝟙 _ :=
    DifferentialGradedModule.Hom.ext (LinearMap.ext fun q ↦
      indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib (DifferentialGradedModule.Hom.toFun (𝟙 QC)) q)
  haveI : IsIso ((toDerivedCategory' (groundDGA R)).map ((restrictScalarsFunctor (baseHom B)).map qQ)) :=
    isIso_Q_restrictScalars (baseHom B) qQ hqQ_qi
  haveI : IsIso ((toDerivedCategory' (groundDGA R)).map σ) :=
    IsIso.of_isIso_fac_right (by rw [← Functor.map_comp, hσ_q, CategoryTheory.Functor.map_id])
  haveI : IsIso ((toDerivedCategory' (groundDGA R)).map ((restrictScalarsFunctor (baseHom C.toDGA)).map u)) :=
    isIso_Q_restrictScalars (baseHom C.toDGA) u hu_qi
  let e1 : restrictScalars (baseHom B) Q ≅ restrictScalars (baseHom C.toDGA) QC :=
    dgModIsoOfEquiv
      { toFun := LinearMap.id
        map_smul := fun (q : Q.M) r ↦ by
          change op (algebraMap R B.A (show R from r)) • q =
            op (incl.toAlgebraHom (algebraMap R C.toDGA.A (show R from r))) • q
          rw [incl.toAlgebraHom.commutes]
        map_grading := fun _ _ hq ↦ hq, map_d := rfl }
      LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
  let e2 : restrictScalars (baseHom C.toDGA) MC ≅ restrictScalars (baseHom B) M :=
    dgModIsoOfEquiv
      { toFun := LinearMap.id
        map_smul := fun (y : M.M) r ↦ by
          change op (incl.toAlgebraHom (algebraMap R C.toDGA.A (show R from r))) • y =
            op (algebraMap R B.A (show R from r)) • y
          rw [incl.toAlgebraHom.commutes]
        map_grading := fun _ _ hy ↦ hy, map_d := rfl }
      LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hσ_Φ_qi : IsIso ((toDerivedCategory' (groundDGA R)).map
      (σ ≫ (restrictScalarsFunctor (baseHom B)).map Φ)) := by
    have heq : σ ≫ (restrictScalarsFunctor (baseHom B)).map Φ =
        e1.hom ≫ (restrictScalarsFunctor (baseHom C.toDGA)).map u ≫ e2.hom :=
      DifferentialGradedModule.Hom.ext (LinearMap.ext fun q ↦ by
        change uBar.toFun (q, 0) - Hlin 0 = u.toFun q
        rw [map_zero, sub_zero]
        exact indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib u.toFun q)
    rw [heq, Functor.map_comp, Functor.map_comp]; infer_instance
  have hΦR : IsIso ((toDerivedCategory' (groundDGA R)).map ((restrictScalarsFunctor (baseHom B)).map Φ)) := by
    rw [Functor.map_comp] at hσ_Φ_qi
    exact IsIso.of_isIso_comp_left ((toDerivedCategory' (groundDGA R)).map σ) _
  haveI : IsIso ((toDerivedCategory' B).map Φ) :=
    isIso_Q_of_map_restrictScalars (baseHom B) Φ hΦR
  exact ⟨(asIso ((toDerivedCategory' B).map qQ)).symm ≪≫ asIso ((toDerivedCategory' B).map Φ)⟩


set_option maxHeartbeats 800000 in
/-- **Uniqueness of `crossingGraphMod R n` from its restriction to `C = puncturedSquareFD R`**:
any `Z` in `D(crossingFD R)` whose restriction along `crossingInclC R` is isomorphic to
`psGraphMod R n` is isomorphic in `D(crossingFD R)` to `crossingGraphMod R n`. -/
theorem crossingGraphMod_unique_of_restrict (R : Type) [CommRing R] (n : ℕ)
    (Z : derivedCategory' (crossingFD R).toDGA)
    (hZ : (derivedRestriction (crossingInclC R)).obj Z ≅
      (toDerivedCategory' (puncturedSquareFD R).toDGA).obj (psGraphMod R n)) :
    Nonempty (Z ≅ (toDerivedCategory' (crossingFD R).toDGA).obj (crossingGraphMod R n)) := by
  classical
  let C := puncturedSquareFD R
  let F_C := crossingFreeExtData R
  let d := crossingDiff R
  let hd_fst := crossingFreeExtData_hd_fst R
  let hd_snd := crossingFreeExtData_hd_snd R
  let hd_sq := crossingFreeExtData_hd_sq R
  let hd_mem := crossingFreeExtData_hd_mem R
  let hd_leib := crossingFreeExtData_hd_leib R
  let hsq := crossingFreeExtData_hsq R
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let Un : DifferentialGradedModule.{0, 0, 0} B := crossingGraphMod R n
  let Yn : DifferentialGradedModule.{0, 0, 0} C.toDGA := psGraphMod R n
  obtain ⟨Q, qU, hqU_qi, hQ⟩ := exists_quasiIso_leftOrthogonal_acyclic B Un
  haveI hqU_iso : IsIso ((toDerivedCategory' B).map qU) :=
    (isIso_q_map_toHomotopyCategory_map_iff B qU).mpr hqU_qi
  obtain ⟨M₀, ⟨eM₀⟩⟩ := exists_toDerivedCategory_iso (show derivedCategory' B from Z)
  obtain ⟨M, qM, hqM_qi, hM⟩ := exists_quasiIso_leftOrthogonal_acyclic B M₀
  haveI : IsIso ((toDerivedCategory' B).map qM) :=
    (isIso_q_map_toHomotopyCategory_map_iff B qM).mpr hqM_qi
  let eM : (toDerivedCategory' B).obj M ≅ Z := asIso ((toDerivedCategory' B).map qM) ≪≫ eM₀
  let QC := restrictScalars incl Q
  let MC := restrictScalars incl M
  have hB_kproj : kProj C.toDGA (restrictScalars incl (regularModule B)) :=
    kProj_twistedSqz_over_C C F_C crossingKRank (crossingKData_hwt R) d hd_fst hd_snd hd_sq hd_mem hd_leib
  have hQC : kProj C.toDGA QC := kProj_restrict incl hB_kproj hQ
  have hMC : kProj C.toDGA MC := kProj_restrict incl hB_kproj hM
  have hQCR : kProj (groundDGA R) (restrictScalars (baseHom C.toDGA) QC) :=
    kProj_restrict (baseHom C.toDGA) (kProj_ground_of_fd C) hQC
  have hMCR : kProj (groundDGA R) (restrictScalars (baseHom C.toDGA) MC) :=
    kProj_restrict (baseHom C.toDGA) (kProj_ground_of_fd C) hMC
  have hYnR : kProj (groundDGA R) (restrictScalars (baseHom C.toDGA) Yn) :=
    kProj_ground_psGraphMod R n
  let eUnY : restrictScalars incl Un ≅ Yn :=
    { hom := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
      inv := { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl } }
  let qY : QC ⟶ Yn := (restrictScalarsFunctor incl).map qU ≫ eUnY.hom
  haveI hqY_qi : IsIso ((toDerivedCategory' C.toDGA).map qY) := by
    have h1 : IsIso ((toDerivedCategory' C.toDGA).map ((restrictScalarsFunctor incl).map qU)) :=
      isIso_Q_restrictScalars incl qU hqU_iso
    have h2 : IsIso ((toDerivedCategory' C.toDGA).map eUnY.hom) :=
      ((toDerivedCategory' C.toDGA).mapIso eUnY).isIso_hom
    rw [Functor.map_comp]
    exact IsIso.comp_isIso
  let hincl_iso : derivedRestriction incl ≅ derivedRestriction (crossingInclC R) :=
    eqToIso (congrArg derivedRestriction (IntegralARC.Lift.dgaHom_ext fun _ ↦ rfl))
  let eQM : (toDerivedCategory' C.toDGA).obj QC ≅ (toDerivedCategory' C.toDGA).obj MC :=
    (derivedRestrictionObjIso incl Q).symm ≪≫
      (derivedRestriction incl).mapIso (asIso ((toDerivedCategory' B).map qU)) ≪≫
      derivedRestrictionObjIso incl Un ≪≫ (toDerivedCategory' C.toDGA).mapIso eUnY ≪≫
      hZ.symm ≪≫ (hincl_iso.symm.app Z) ≪≫
      (derivedRestriction incl).mapIso eM.symm ≪≫ derivedRestrictionObjIso incl M
  obtain ⟨u, hu_eq⟩ := toDerived_surj_kProj hQC eQM.hom
  haveI hu_qi : IsIso ((toDerivedCategory' C.toDGA).map u) := by rw [hu_eq]; infer_instance
  -- Transfer exactness in degree 0 from `crossingKHomComplex R n n` to `twistPairComplex K QC MC`
  have hex_YY : ExactAt (twistPairComplex (crossingKData R) Yn Yn) 0 :=
    (exactAt_iff_of_isQuasiIsoAt
      (isQuasiIso_ofIso (crossingKHomIsoSixTermCone R n n) 0)).mpr
      (sixTermCone_exactAt_diag R n (by decide) (by decide)) |>
    (exactAt_iff_of_isQuasiIsoAt
      (isQuasiIso_ofIso (twistPairHomIso (crossingKData R) Yn Yn) 0)).mp
  have hinv_u := fun v : Fin C.numVertices ↦ exists_homotopyInverse_of_kProj
    (kProj_idemCorner QC (C.idem v) (C.idem_deg0 v) (C.idem_d v) (C.idem_self v) hQCR)
    (kProj_idemCorner MC (C.idem v) (C.idem_deg0 v) (C.idem_d v) (C.idem_self v) hMCR)
    (idemCornerHom u (C.idem v) (C.idem_deg0 v) (C.idem_d v))
    (isIso_Q_idemCornerHom u hu_qi (C.idem v) (C.idem_deg0 v) (C.idem_d v) (C.idem_self v))
  have hinv_qY := fun v : Fin C.numVertices ↦ exists_homotopyInverse_of_kProj
    (kProj_idemCorner QC (C.idem v) (C.idem_deg0 v) (C.idem_d v) (C.idem_self v) hQCR)
    (kProj_idemCorner Yn (C.idem v) (C.idem_deg0 v) (C.idem_d v) (C.idem_self v) hYnR)
    (idemCornerHom qY (C.idem v) (C.idem_deg0 v) (C.idem_d v))
    (isIso_Q_idemCornerHom qY hqY_qi (C.idem v) (C.idem_deg0 v) (C.idem_d v) (C.idem_self v))
  have hex_QY : ExactAt (twistPairComplex (crossingKData R) QC Yn) 0 :=
    (exactAt_iff_of_isQuasiIsoAt
      (twistPairPre_qi C.idem_deg0 C.idem_d C.idem_self (crossingKData R) F_C.vL F_C.vR F_C.f_eq
        crossingKRank (crossingKData_hwt R) qY Yn hinv_qY 0)).mp hex_YY
  have hex_QQ : ExactAt (twistPairComplex (crossingKData R) QC QC) 0 :=
    (exactAt_iff_of_isQuasiIsoAt
      (twistPairPost_qi C.idem_deg0 C.idem_d C.idem_self (crossingKData R) F_C.vL F_C.vR F_C.f_eq
        crossingKRank (crossingKData_hwt R) QC qY hinv_qY 0)).mpr hex_QY
  have hex_QM : ExactAt (twistPairComplex (crossingKData R) QC MC) 0 :=
    (exactAt_iff_of_isQuasiIsoAt
      (twistPairPost_qi C.idem_deg0 C.idem_d C.idem_self (crossingKData R) F_C.vL F_C.vR F_C.f_eq
        crossingKRank (crossingKData_hwt R) QC u hinv_u 0)).mp hex_QQ
  -- Build the degree-0 defect cocycle Δ via generic abstract helper
  exact (sqz_unique_of_exact_zero C F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Q M u hu_qi hex_QM).elim
    fun eQ_to_M ↦ ⟨eM.symm ≪≫ eQ_to_M.symm ≪≫ asIso ((toDerivedCategory' B).map qU)⟩

end IntegralARC.Crossing
