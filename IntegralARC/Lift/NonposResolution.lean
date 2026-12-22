module

public import IntegralARC.Lift.FiniteDirectedResolution

/-!
# Nonpositive finite cell models

Over a nonpositive finite directed DG algebra over a PID, a module with bounded finitely
generated vertex cohomology and no positive vertex cohomology has a finite cell model that is
itself concentrated in nonpositive degrees. The proof repeats the vertex-clearing resolution of
`Lift/FiniteDirectedResolution.lean`, choosing every generator in a nonpositive degree.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

namespace FiniteDirectedDGA

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGradedModule
open scoped DirectSum

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

private lemma mappingConeTriangle_mem_distTriang' {R : Type 0} [CommRing R]
    {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} A} (f : K ⟶ L) :
    mappingConeTriangle f ∈ distTriang (HomotopyCategory A) := by
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle f
  exact isomorphic_distinguished _ (associatedTriangle_mem_distTriang A f' g' hfg') _ e_cone.symm

section Nonpos

variable {R : Type 0} [CommRing R] (A : FiniteDirectedDGA R)

/-- A DG module concentrated in nonpositive degrees. -/
def IsNonposMod (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) : Prop :=
  ∀ n : ℤ, 0 < n → M.grading n = ⊥

/-- A DG module without positive vertex cohomology. -/
def NoPosCohom (M : DifferentialGradedModule.{0, 0, 0} A.toDGA) : Prop :=
  ∀ (i : Fin A.numVertices) (n : ℤ), 0 < n → Subsingleton (A.vertexCohom M i n)

variable {A}

lemma IsNonposMod.noPosCohom {M : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (hM : A.IsNonposMod M) : A.NoPosCohom M := by
  intro i n hn
  refine ⟨fun a b ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  congr 1; apply Subtype.ext
  have hx := x.2.1; rw [hM n hn] at hx
  have hy := y.2.1; rw [hM n hn] at hy
  exact ((Submodule.mem_bot R).mp hx).trans ((Submodule.mem_bot R).mp hy).symm

lemma isNonposMod_zeroDGMod : A.IsNonposMod A.zeroDGMod := by
  intro n _
  have : Subsingleton A.zeroDGMod.M := inferInstanceAs (Subsingleton (Fin 0 → R))
  rw [Submodule.eq_bot_iff]
  intro x _
  exact Subsingleton.elim _ _

lemma vertexProj_isNonposMod (hA : ∀ n : ℤ, 0 < n → A.toDGA.grading n = ⊥)
    (i : Fin A.numVertices) : A.IsNonposMod (A.vertexProj i) := by
  intro n hn
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : x.1 ∈ A.toDGA.grading n := hx
  rw [hA n hn] at hx'
  exact Subtype.ext ((Submodule.mem_bot R).mp hx')

lemma directSumVertexProj_isNonposMod (hA : ∀ n : ℤ, 0 < n → A.toDGA.grading n = ⊥)
    (i : Fin A.numVertices) {m : ℕ} (deg : Fin m → ℤ) (hdeg : ∀ s, deg s ≤ 0) :
    A.IsNonposMod (directSumObj (fun s : Fin m ↦ shift (A.vertexProj i) (-(deg s)))) := by
  intro n hn
  rw [Submodule.eq_bot_iff]
  intro x hx
  let F := fun s : Fin m ↦ shift (A.vertexProj i) (-(deg s))
  let x' : ⨁ s : Fin m, (F s).M := x
  change x' = 0
  apply DirectSum.ext; intro s
  have h1 : x' s ∈ (F s).grading n := hx s
  have h2 : x' s ∈ (A.vertexProj i).grading (n + -(deg s)) := h1
  rw [vertexProj_isNonposMod hA i _ (by have := hdeg s; omega)] at h2
  rw [DirectSum.zero_apply]
  exact (Submodule.mem_bot R).mp h2

lemma isNonposMod_shift_cone {F K : DifferentialGradedModule.{0, 0, 0} A.toDGA}
    (g : K ⟶ shift F 1) (hF : A.IsNonposMod F) (hK : A.IsNonposMod K) :
    A.IsNonposMod (shift (coneModule g) (-1)) := by
  intro n hn
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hx' : x ∈ (coneModule g).grading (n + -1) := hx
  have hdeg := ((cone g).grading_iff (n + -1) x).mp hx'
  have h1 : ((cone g).coordinates x).1 ∈ F.grading (n + -1 + 1) := hdeg.1
  have h2 := hdeg.2
  rw [hF _ (by omega)] at h1
  rw [hK _ (by omega)] at h2
  apply (cone g).coordinates.injective
  rw [map_zero]
  exact Prod.ext ((Submodule.mem_bot R).mp h1) ((Submodule.mem_bot R).mp h2)

lemma cone_noPosCohom {K L : DifferentialGradedModule.{0, 0, 0} A.toDGA} (f : K ⟶ L)
    (hK : A.IsNonposMod K) (hL : A.NoPosCohom L) : A.NoPosCohom (coneModule f) := by
  intro i n hn
  let := K.rmodule; let := L.rmodule; let := (coneModule f).rmodule
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ c : A.vertexCohom (coneModule f) i n, c = 0 from (h0 a).trans (h0 b).symm
  intro c
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [Submodule.Quotient.mk_eq_zero]
  let p := (cone f).coordinates z.1
  have hdeg := ((cone f).grading_iff n z.1).mp z.2.1
  have hp2 : p.2 = 0 := by
    have h := hdeg.2
    rw [hK (n + 1) (by omega)] at h
    exact (Submodule.mem_bot R).mp h
  have hidem : MulOpposite.op (A.idem i) • p.1 = p.1 := by
    have h := congrArg (cone f).coordinates z.2.2.1
    exact congrArg Prod.fst h
  have hdiff : L.d p.1 + f.toFun p.2 = 0 := by
    have h := congrArg Prod.fst ((cone f).differential z.1)
    rw [z.2.2.2, map_zero] at h; exact h.symm
  rw [hp2, map_zero, add_zero] at hdiff
  let lz : A.vertexCocycles L i n := ⟨p.1, hdeg.1, hidem, hdiff⟩
  have hL0 := hL i n hn
  have hlz : (Submodule.Quotient.mk lz : A.vertexCohom L i n) = 0 := Subsingleton.elim _ _
  obtain ⟨y, hy_deg, hy_idem, hy_d⟩ := (Submodule.Quotient.mk_eq_zero _).mp hlz
  let y' : (coneModule f).M := (cone f).coordinates.symm (y, 0)
  refine ⟨y', ?_, ?_, ?_⟩
  · rw [(cone f).grading_iff, (cone f).coordinates.apply_symm_apply]
    exact ⟨hy_deg, Submodule.zero_mem _⟩
  · apply (cone f).coordinates.injective
    change (MulOpposite.op (A.idem i) • y, MulOpposite.op (A.idem i) • (0 : K.M)) = (y, 0)
    rw [smul_zero, hy_idem]
  · apply (cone f).coordinates.injective
    rw [(cone f).differential, (cone f).coordinates.apply_symm_apply]
    change (L.d y + f.toFun 0, -K.d 0) = p
    apply Prod.ext
    · change L.d y + f.toFun 0 = p.1
      rw [map_zero, add_zero]; exact hy_d
    · change -K.d 0 = p.2
      rw [map_zero, neg_zero, hp2]

end Nonpos

section PIDVertexClearing

variable {R : Type 0} [CommRing R]
variable (A : FiniteDirectedDGA R)

/-- Helper: given a finite vertex-projective cell module `F`, a morphism `φ : F ⟶ Y`, and a
finite vertex-projective cell module `K_Z` isomorphic in `D(A)` to `coneModule φ`, lift the
connecting map to produce `K` (`HasFiniteVertexCell A K`) isomorphic in `D(A)` to `Y`! -/
private lemma nonpos_pullback_cone
    {F Y K_Z : DifferentialGradedModule.{0, 0, 0} A.toDGA} (φ : F ⟶ Y)
    (hF : A.HasFiniteVertexCell F) (hKZ : A.HasFiniteVertexCell K_Z)
    (hFn : A.IsNonposMod F) (hKZn : A.IsNonposMod K_Z)
    (eZ : (toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj K_Z ≅
      (toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj (coneModule φ)) :
    ∃ K : DifferentialGradedModule.{0, 0, 0} A.toDGA, A.HasFiniteVertexCell K ∧ A.IsNonposMod K ∧
      Nonempty ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj K ≅
        (toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj Y) := by
  let Q := (quasiIsomorphisms' A.toDGA).Q
  let QD := toHomotopyCategory A.toDGA ⋙ Q
  -- Target connecting morphism `Q(cone φ) → Q(F[1])` from `mappingConeTriangle φ`
  let Tφ := Q.mapTriangle.obj (mappingConeTriangle φ)
  have hTφ : Tφ ∈ distTriang (derivedCategory' A.toDGA) :=
    Q.map_distinguished _ (mappingConeTriangle_mem_distTriang' φ)
  -- Rotate `Tφ` twice: `cone φ → F[1] → Y[1] → (cone φ)[1]`
  let Tφ2 := Tφ.rotate.rotate
  have hTφ2 : Tφ2 ∈ distTriang (derivedCategory' A.toDGA) :=
    rot_of_distTriang _ (rot_of_distTriang Tφ hTφ)
  -- Lift `eZ.hom ≫ Tφ.mor₃ : QD K_Z ⟶ (QD F)⟦1⟧ ≅ QD (shift F 1)` to an actual DG map `g : K_Z ⟶ shift F 1`
  let eF1 : (QD.obj F)⟦(1 : ℤ)⟧ ≅ QD.obj (DifferentialGradedModule.shift F 1) :=
    ((Q.commShiftIso (1 : ℤ)).symm.app ((toHomotopyCategory A.toDGA).obj F)) ≪≫
    Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A.toDGA) ℤ F 1))
  let targetMor : QD.obj K_Z ⟶ QD.obj (DifferentialGradedModule.shift F 1) :=
    eZ.hom ≫ Tφ.mor₃ ≫ eF1.hom
  obtain ⟨gK, hgK⟩ := (HasFiniteVertexCell.bijective_q_map A hKZ (DifferentialGradedModule.shift F 1)).2 targetMor
  obtain ⟨g, rfl⟩ := Quot.exists_rep gK
  -- Take `K := shift (coneModule g) (-1)`
  let K := DifferentialGradedModule.shift (coneModule g) (-1)
  have hK : A.HasFiniteVertexCell K := (hKZ.cone g (hF.shift 1)).shift (-1)
  let Tg := Q.mapTriangle.obj (mappingConeTriangle g)
  have hTg : Tg ∈ distTriang (derivedCategory' A.toDGA) :=
    Q.map_distinguished _ (mappingConeTriangle_mem_distTriang' g)
  have hcomm : Tg.mor₁ ≫ eF1.inv = eZ.hom ≫ Tφ2.mor₁ := by
    have hg' : Q.map ((toHomotopyCategory A.toDGA).map g) = targetMor := hgK
    change Q.map ((toHomotopyCategory A.toDGA).map g) ≫ eF1.inv = eZ.hom ≫ Tφ.mor₃
    rw [hg']
    dsimp only [targetMor]
    rw [Category.assoc]
    congr 1
    exact (Category.assoc _ _ _).trans (by erw [eF1.hom_inv_id, Category.comp_id])
  let eTri : Tg ≅ Tφ2 := isoTriangleOfIso₁₂ Tg Tφ2 hTg hTφ2 eZ eF1.symm hcomm
  -- `eTri` gives `QD (coneModule g) ≅ (QD Y)⟦1⟧`, hence `QD K ≅ QD Y`!
  let eCone : QD.obj (coneModule g) ≅ (QD.obj Y)⟦(1 : ℤ)⟧ := Triangle.π₃.mapIso eTri
  let eK_shift : QD.obj K ≅ (QD.obj (coneModule g))⟦(-1 : ℤ)⟧ :=
    Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A.toDGA) ℤ (coneModule g) (-1)).symm) ≪≫
    (Q.commShiftIso (-1 : ℤ)).app ((toHomotopyCategory A.toDGA).obj (coneModule g))
  let eY : QD.obj K ≅ QD.obj Y :=
    eK_shift ≪≫
    (shiftFunctor (derivedCategory' A.toDGA) (-1 : ℤ)).mapIso eCone ≪≫
    (shiftFunctorAdd' (derivedCategory' A.toDGA) (1 : ℤ) (-1 : ℤ) 0 (by omega)).symm.app (QD.obj Y) ≪≫
    (shiftFunctorZero (derivedCategory' A.toDGA) ℤ).app (QD.obj Y)
  exact ⟨K, hK, isNonposMod_shift_cone g hFn hKZn, ⟨eY⟩⟩

/-- Helper: given a finite generating family at each degree `p ∈ [lo, hi]` for `H^p(Y e_i)`,
build a finite direct sum `F₁` of shifted `vertexProj A i` and a morphism `φ₁ : F₁ ⟶ Y`
which is surjective on `vertexCohom` at vertex `i` in every degree `p : ℤ`! -/
private lemma nonpos_surj_at_vertex
    (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA) (hY : A.HasBoundedFGCohomology Y)
    (i : Fin A.numVertices) (hpos : ∀ p : ℤ, 0 < p → Subsingleton (A.vertexCohom Y i p)) :
    ∃ (m : ℕ) (deg : Fin m → ℤ) (z : ∀ s : Fin m, A.vertexCocycles Y i (deg s)),
      (∀ s, deg s ≤ 0) ∧ ∀ p : ℤ, Function.Surjective
        (A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p) := by
  obtain ⟨lo, hi, hbd⟩ := hY.bounded
  let S : Finset ℤ := Finset.Icc lo (min hi 0)
  -- For each `p ∈ S`, pick a finite generating set `Fin (cnt p) → vertexCohom A Y i p`
  have hgen : ∀ p : S, ∃ (cnt : ℕ) (g : Fin cnt → A.vertexCocycles Y i p.1),
      Submodule.span R (Set.range (fun k ↦ (Submodule.Quotient.mk (g k) : A.vertexCohom Y i p.1))) = ⊤ := by
    intro p
    have := hY.finite i p.1
    obtain ⟨cnt, t, ht⟩ := Module.Finite.exists_fin (R := R) (M := A.vertexCohom Y i p.1)
    have hsurj : ∀ k : Fin cnt, ∃ z : A.vertexCocycles Y i p.1, Submodule.Quotient.mk z = t k :=
      fun k ↦ Submodule.Quotient.mk_surjective _ (t k)
    choose g hg using hsurj
    exact ⟨cnt, g, by simpa [hg] using ht⟩
  choose cnt g hg using hgen
  -- Flatten `Σ p : S, Fin (cnt p)` to `Fin m`
  let eqIdx : (p : S) × Fin (cnt p) ≃ Fin (Fintype.card ((p : S) × Fin (cnt p))) :=
    Fintype.equivFin _
  let m := Fintype.card ((p : S) × Fin (cnt p))
  let deg : Fin m → ℤ := fun s ↦ (eqIdx.symm s).1.1
  let z : ∀ s : Fin m, A.vertexCocycles Y i (deg s) := fun s ↦ g (eqIdx.symm s).1 (eqIdx.symm s).2
  refine ⟨m, deg, z, fun s ↦
    (Finset.mem_Icc.mp (eqIdx.symm s).1.2).2.trans (min_le_right _ _), fun p c ↦ ?_⟩
  by_cases hp : p ∈ S
  · let pS : S := ⟨p, hp⟩
    have hc : c ∈ Submodule.span R
        (Set.range (fun k : Fin (cnt pS) ↦ (Submodule.Quotient.mk (g pS k) : A.vertexCohom Y i p))) := by
      rw [hg pS]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hc
    obtain ⟨coeff, hcoeff⟩ := hc
    -- Build `cFun : {s : Fin m // deg s = p} → R` placing `coeff k` at `eqIdx ⟨pS, k⟩`
    classical
    let cFun : {s : Fin m // deg s = p} → R := fun s ↦
      if h : (eqIdx.symm s.1).1 = pS then coeff (h ▸ (eqIdx.symm s.1).2) else 0
    refine ⟨(A.directSumVertexProjCohomEquiv i deg p).symm cFun, ?_⟩
    rw [A.directSumVertexProjHom_cohom_comp_symm]
    -- Reindex the sum over `{s : Fin m // deg s = p}` by `k : Fin (cnt pS)`
    let eK : Fin (cnt pS) ≃ {s : Fin m // deg s = p} :=
      { toFun := fun k ↦ ⟨eqIdx ⟨pS, k⟩, by dsimp only [deg]; rw [eqIdx.symm_apply_apply]⟩
        invFun := fun s ↦
          have h1 : (eqIdx.symm s.1).1 = pS := Subtype.ext s.2
          h1 ▸ (eqIdx.symm s.1).2
        left_inv := fun k ↦ by
          have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
          have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩) (h1 : q.1 = pS),
              h1 ▸ q.2 = k := by intro q hq; subst hq; intro _; rfl
          exact hcast _ hsymm _
        right_inv := fun s ↦ by
          apply Subtype.ext
          have h1 : (eqIdx.symm s.1).1 = pS := Subtype.ext s.2
          have hstep : ∀ (p' : S) (k' : Fin (cnt p')) (h1 : p' = pS),
              (⟨pS, h1 ▸ k'⟩ : (p : S) × Fin (cnt p)) = ⟨p', k'⟩ := by
            rintro _ k' rfl; rfl
          change eqIdx ⟨pS, h1 ▸ (eqIdx.symm s.1).2⟩ = s.1
          rw [hstep (eqIdx.symm s.1).1 (eqIdx.symm s.1).2 h1, eqIdx.apply_symm_apply] }
    rw [← Equiv.sum_comp eK]
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcf : cFun (eK k) = coeff k := by
      dsimp only [cFun, eK, Equiv.coe_fn_mk]
      have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
      have h1 : (eqIdx.symm (eqIdx ⟨pS, k⟩)).1 = pS := by rw [hsymm]
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩) (h2 : q.1 = pS),
          coeff (h2 ▸ q.2) = coeff k := by intro q hq; subst hq; intro _; rfl
      exact hcast _ hsymm h1
    rw [hcf]
    congr 1; congr 1; apply Subtype.ext
    dsimp only [z, eK, Equiv.coe_fn_mk]
    have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
    have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩), (g q.1 q.2).1 = (g pS k).1 := by
      intro q hq; subst hq; rfl
    exact hcast _ hsymm
  · -- Outside `[lo, hi]`, `vertexCohom A Y i p` is subsingleton!
    have hsub : Subsingleton (A.vertexCohom Y i p) := by
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hp
      rcases hp with h | h
      · exact hbd i p (Or.inl h)
      · rcases min_lt_iff.mp h with h | h
        · exact hbd i p (Or.inr h)
        · exact hpos p h
    exact ⟨0, @Subsingleton.elim _ hsub _ c⟩

/-- Helper: if `Y₁` has `HasBoundedFGCohomology` and `vertexCohom A Y₁ i p` is FREE over `R`
for every `p : ℤ`, build a finite direct sum `F₂` of shifted `vertexProj A i` and `φ₂ : F₂ ⟶ Y₁`
inducing a BIJECTION on `vertexCohom` at vertex `i` in every degree `p : ℤ`! -/
private lemma nonpos_bij_at_vertex
    (Y₁ : DifferentialGradedModule.{0, 0, 0} A.toDGA) (hY₁ : A.HasBoundedFGCohomology Y₁)
    (i : Fin A.numVertices)
    (hfree : ∀ p : ℤ, Module.Free R (A.vertexCohom Y₁ i p))
    (hpos : ∀ p : ℤ, 0 < p → Subsingleton (A.vertexCohom Y₁ i p)) :
    ∃ (m : ℕ) (deg : Fin m → ℤ) (z : ∀ s : Fin m, A.vertexCocycles Y₁ i (deg s)),
      (∀ s, deg s ≤ 0) ∧ ∀ p : ℤ, Function.Bijective
        (A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p) := by
  obtain ⟨lo, hi, hbd⟩ := hY₁.bounded
  let S : Finset ℤ := Finset.Icc lo (min hi 0)
  have hbas : ∀ p : S, ∃ (cnt : ℕ) (b : Module.Basis (Fin cnt) R (A.vertexCohom Y₁ i p.1))
      (g : Fin cnt → A.vertexCocycles Y₁ i p.1),
      ∀ k, Submodule.Quotient.mk (g k) = b k := by
    intro p
    have := hY₁.finite i p.1
    have := hfree p.1
    let b0 := Module.Free.chooseBasis R (A.vertexCohom Y₁ i p.1)
    let cnt := Fintype.card (Module.Free.ChooseBasisIndex R (A.vertexCohom Y₁ i p.1))
    let b : Module.Basis (Fin cnt) R (A.vertexCohom Y₁ i p.1) :=
      b0.reindex (Fintype.equivFin _)
    have hsurj : ∀ k : Fin cnt, ∃ z : A.vertexCocycles Y₁ i p.1, Submodule.Quotient.mk z = b k :=
      fun k ↦ Submodule.Quotient.mk_surjective _ (b k)
    choose g hg using hsurj
    exact ⟨cnt, b, g, hg⟩
  choose cnt b g hg using hbas
  let eqIdx : (p : S) × Fin (cnt p) ≃ Fin (Fintype.card ((p : S) × Fin (cnt p))) :=
    Fintype.equivFin _
  let m := Fintype.card ((p : S) × Fin (cnt p))
  let deg : Fin m → ℤ := fun s ↦ (eqIdx.symm s).1.1
  let z : ∀ s : Fin m, A.vertexCocycles Y₁ i (deg s) := fun s ↦ g (eqIdx.symm s).1 (eqIdx.symm s).2
  refine ⟨m, deg, z, fun s ↦
    (Finset.mem_Icc.mp (eqIdx.symm s).1.2).2.trans (min_le_right _ _), fun p ↦ ?_⟩
  -- Check bijectivity by composing with `(directSumVertexProjCohomEquiv i deg p).symm`!
  suffices hbij : Function.Bijective
      (fun c : {s : Fin m // deg s = p} → R ↦
        A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p
          ((A.directSumVertexProjCohomEquiv i deg p).symm c)) by
    have hcomp : A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p =
        (fun c ↦ A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p
          ((A.directSumVertexProjCohomEquiv i deg p).symm c)) ∘
        (A.directSumVertexProjCohomEquiv i deg p) := by
      ext x; simp
    rw [hcomp]
    exact hbij.comp (A.directSumVertexProjCohomEquiv i deg p).bijective
  by_cases hp : p ∈ S
  · let pS : S := ⟨p, hp⟩
    let eK : Fin (cnt pS) ≃ {s : Fin m // deg s = p} :=
      { toFun := fun k ↦ ⟨eqIdx ⟨pS, k⟩, by dsimp only [deg]; rw [eqIdx.symm_apply_apply]⟩
        invFun := fun s ↦
          have h1 : (eqIdx.symm s.1).1 = pS := Subtype.ext s.2
          h1 ▸ (eqIdx.symm s.1).2
        left_inv := fun k ↦ by
          have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
          have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩) (h1 : q.1 = pS),
              h1 ▸ q.2 = k := by intro q hq; subst hq; intro _; rfl
          exact hcast _ hsymm _
        right_inv := fun s ↦ by
          apply Subtype.ext
          have h1 : (eqIdx.symm s.1).1 = pS := Subtype.ext s.2
          have hstep : ∀ (p' : S) (k' : Fin (cnt p')) (h1 : p' = pS),
              (⟨pS, h1 ▸ k'⟩ : (p : S) × Fin (cnt p)) = ⟨p', k'⟩ := by
            rintro _ k' rfl; rfl
          change eqIdx ⟨pS, h1 ▸ (eqIdx.symm s.1).2⟩ = s.1
          rw [hstep (eqIdx.symm s.1).1 (eqIdx.symm s.1).2 h1, eqIdx.apply_symm_apply] }
    have hfun : (fun c : {s : Fin m // deg s = p} → R ↦
          A.vertexCohomMap (A.directSumVertexProjHom i deg z) i p
            ((A.directSumVertexProjCohomEquiv i deg p).symm c)) =
        (b pS).equivFun.symm ∘ (Equiv.arrowCongr eK.symm (Equiv.refl R)) := by
      funext c
      rw [A.directSumVertexProjHom_cohom_comp_symm, ← Equiv.sum_comp eK]
      simp only [Function.comp_apply, Module.Basis.equivFun_symm_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← hg pS k]
      have hterm : Submodule.Quotient.mk (⟨(z (eK k).1).1,
          Eq.mp (congrArg (fun d ↦ (z (eK k).1).1 ∈ Y₁.grading d) (eK k).2) (z (eK k).1).2.1,
          (z (eK k).1).2.2.1, (z (eK k).1).2.2.2⟩ : A.vertexCocycles Y₁ i p) =
          (Submodule.Quotient.mk (g pS k) : A.vertexCohom Y₁ i p) := by
        congr 1; apply Subtype.ext
        dsimp only [z, eK, Equiv.coe_fn_mk]
        have hsymm : eqIdx.symm (eqIdx ⟨pS, k⟩) = ⟨pS, k⟩ := eqIdx.symm_apply_apply ⟨pS, k⟩
        have hcast : ∀ (q : (p : S) × Fin (cnt p)) (hq : q = ⟨pS, k⟩), (g q.1 q.2).1 = (g pS k).1 := by
          intro q hq; subst hq; rfl
        exact hcast _ hsymm
      rw [hterm]
      rfl
    rw [hfun]
    exact (b pS).equivFun.symm.bijective.comp (Equiv.arrowCongr eK.symm (Equiv.refl R)).bijective
  · -- Outside `S`, both sides are subsingletons!
    have hsubY : Subsingleton (A.vertexCohom Y₁ i p) := by
      have hp' := hp
      simp only [S, Finset.mem_Icc, not_and_or, not_le] at hp'
      rcases hp' with h | h
      · exact hbd i p (Or.inl h)
      · rcases min_lt_iff.mp h with h | h
        · exact hbd i p (Or.inr h)
        · exact hpos p h
    have hempty : IsEmpty {s : Fin m // deg s = p} :=
      ⟨fun ⟨s, hs⟩ ↦ hp (hs ▸ (eqIdx.symm s).1.2)⟩
    have : Subsingleton ({s : Fin m // deg s = p} → R) := inferInstance
    have : Subsingleton (A.vertexCohom Y₁ i p) := hsubY
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩

/-- Inductive 2-step PID vertex-clearing: if `Y` has `HasBoundedFGCohomology A Y` and is
already cleared on vertices `0, ..., m - 1`, then `Y` is isomorphic in `D(A)` to a finite
vertex-projective cell module `K`. -/
private lemma nonpos_iso_of_cleared [IsDomain R] [IsPrincipalIdealRing R] (hA : ∀ n : ℤ, 0 < n → A.toDGA.grading n = ⊥) :
    ∀ (k m : ℕ), m + k = A.numVertices →
      ∀ (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA),
        A.HasBoundedFGCohomology Y → A.NoPosCohom Y →
        (∀ j : Fin A.numVertices, j.val < m → ∀ n : ℤ, Subsingleton (A.vertexCohom Y j n)) →
        ∃ K : DifferentialGradedModule.{0, 0, 0} A.toDGA, A.HasFiniteVertexCell K ∧ A.IsNonposMod K ∧
          Nonempty ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj K ≅
            (toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).obj Y) := by
  intro k
  induction k with
  | zero =>
    intro m hm Y _ _ hclear
    have hall : ∀ (j : Fin A.numVertices) (n : ℤ), Subsingleton (A.vertexCohom Y j n) :=
      fun j n ↦ hclear j (by omega) n
    have hacyc : ∀ (n : ℤ) (x : Y.M), x ∈ Y.grading n → Y.d x = 0 →
        ∃ y : Y.M, y ∈ Y.grading (n - 1) ∧ Y.d y = x :=
      A.isAcyclic_of_vertexCohom_subsingleton Y hall
    let z0 : A.zeroDGMod ⟶ Y :=
      { toFun := 0
        map_smul := fun _ _ ↦ (smul_zero _).symm
        map_grading := fun _ _ _ ↦ Submodule.zero_mem _
        map_d := by ext _; simp }
    have hqi : IsQuasiIsomorphism z0 := by
      intro n
      have : Subsingleton A.zeroDGMod.M := inferInstanceAs (Subsingleton (Fin 0 → R))
      refine ⟨fun m hm hdm ↦ ?_, fun _ _ _ _ ↦ ⟨0, trivial, Subsingleton.elim _ _⟩⟩
      obtain ⟨y, hy_deg, hy_d⟩ := hacyc n m hm hdm
      exact ⟨0, trivial, rfl, y, hy_deg, by simp [z0, hy_d]⟩
    have hqiso : IsIso ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).map z0) :=
      (isIso_q_map_toHomotopyCategory_map_iff A.toDGA z0).2 (quasiIso_of_isQuasiIsomorphism z0 hqi)
    exact ⟨A.zeroDGMod, A.hasFiniteVertexCell_zeroDGMod, isNonposMod_zeroDGMod,
      ⟨@asIso _ _ _ _ _ hqiso⟩⟩
  | succ k ih =>
    intro m hm Y hY hYp hclear
    let i : Fin A.numVertices := ⟨m, by omega⟩
    -- Step 1: Surjective kill at vertex `i`
    obtain ⟨m₁, deg₁, z₁, hdeg₁, hsurj₁⟩ := A.nonpos_surj_at_vertex Y hY i (hYp i)
    let F₁ := directSumObj (fun s : Fin m₁ ↦ shift (A.vertexProj i) (-(deg₁ s)))
    let φ₁ : F₁ ⟶ Y := A.directSumVertexProjHom i deg₁ z₁
    have hF₁ : A.HasFiniteVertexCell F₁ :=
      HasFiniteVertexCell.directSumFin fun s ↦ (HasFiniteVertexCell.vertexProj i).shift _
    let Y₁ := coneModule φ₁
    have hY₁ : A.HasBoundedFGCohomology Y₁ :=
      A.cone_hasBoundedFGCohomology φ₁ hF₁.hasBoundedFGCohomology hY
    have hF₁n : A.IsNonposMod F₁ := directSumVertexProj_isNonposMod hA i deg₁ hdeg₁
    have hY₁p : A.NoPosCohom Y₁ := cone_noPosCohom φ₁ hF₁n hYp
    -- On `Y₁`, `vertexCohom A Y₁ i p ≃ ker(φ₁*_{p+1})`, which is FREE over the PID `R`!
    have hY₁_free : ∀ p : ℤ, Module.Free R (A.vertexCohom Y₁ i p) := by
      intro p
      let e1 := A.coneVertexCohomEquivKer φ₁ i hsurj₁ p
      let e2 := A.directSumVertexProjCohomEquiv i deg₁ (p + 1)
      let sub : Submodule R ({s : Fin m₁ // deg₁ s = p + 1} → R) :=
        (LinearMap.ker (A.vertexCohomMap φ₁ i (p + 1))).map e2.toLinearMap
      let eSub : LinearMap.ker (A.vertexCohomMap φ₁ i (p + 1)) ≃ₗ[R] sub :=
        e2.submoduleMap (LinearMap.ker (A.vertexCohomMap φ₁ i (p + 1)))
      have : Module.Free R sub :=
        Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun R {s : Fin m₁ // deg₁ s = p + 1}) sub).2
      exact Module.Free.of_equiv (e1.trans eSub).symm
    -- Step 2: Isomorphic kill at vertex `i`
    obtain ⟨m₂, deg₂, z₂, hdeg₂, hbij₂⟩ := A.nonpos_bij_at_vertex Y₁ hY₁ i hY₁_free (hY₁p i)
    let F₂ := directSumObj (fun s : Fin m₂ ↦ shift (A.vertexProj i) (-(deg₂ s)))
    let φ₂ : F₂ ⟶ Y₁ := A.directSumVertexProjHom i deg₂ z₂
    have hF₂ : A.HasFiniteVertexCell F₂ :=
      HasFiniteVertexCell.directSumFin fun s ↦ (HasFiniteVertexCell.vertexProj i).shift _
    let Y₂ := coneModule φ₂
    have hY₂ : A.HasBoundedFGCohomology Y₂ :=
      A.cone_hasBoundedFGCohomology φ₂ hF₂.hasBoundedFGCohomology hY₁
    have hF₂n : A.IsNonposMod F₂ := directSumVertexProj_isNonposMod hA i deg₂ hdeg₂
    have hY₂p : A.NoPosCohom Y₂ := cone_noPosCohom φ₂ hF₂n hY₁p
    -- `Y₂` is cleared on all vertices `< m + 1`!
    have hclear₂ : ∀ j : Fin A.numVertices, j.val < m + 1 →
        ∀ n : ℤ, Subsingleton (A.vertexCohom Y₂ j n) := by
      intro j hj n
      by_cases hjm : j.val < m
      · have hlt : j < i := hjm
        let e2 := A.coneVertexCohomEquivOfLeftZero φ₂ j
          (A.directSumVertexProj_directed_zero hlt deg₂) n
        let e1 := A.coneVertexCohomEquivOfLeftZero φ₁ j
          (A.directSumVertexProj_directed_zero hlt deg₁) n
        have := hclear j hjm n
        exact (e2.trans e1).toEquiv.subsingleton
      · have hjeq : j = i := Fin.ext (by change j.val = m; omega)
        subst hjeq
        exact A.cone_vertexCohom_subsingleton_of_bijective φ₂ i hbij₂ n
    -- Apply IH to `Y₂` and pull back twice!
    obtain ⟨K₂, hK₂, hK₂n, ⟨e₂⟩⟩ := ih (m + 1) (by omega) Y₂ hY₂ hY₂p hclear₂
    obtain ⟨K₁, hK₁, hK₁n, ⟨e₁⟩⟩ := A.nonpos_pullback_cone φ₂ hF₂ hK₂ hF₂n hK₂n e₂
    exact A.nonpos_pullback_cone φ₁ hF₁ hK₁ hF₁n hK₁n e₁

/-- **Nonpositive finite cell models.** Over a nonpositive finite directed DG algebra over a
PID, a module with bounded finitely generated vertex cohomology and no positive vertex
cohomology receives a quasi-isomorphism from a nonpositive finite cell. -/
theorem exists_nonpos_finiteVertexCell_qiso [IsDomain R] [IsPrincipalIdealRing R] (hA : ∀ n : ℤ, 0 < n → A.toDGA.grading n = ⊥)
    (Y : DifferentialGradedModule.{0, 0, 0} A.toDGA) (hY : A.HasBoundedFGCohomology Y)
    (hYp : A.NoPosCohom Y) :
    ∃ (K : DifferentialGradedModule.{0, 0, 0} A.toDGA) (q : K ⟶ Y),
      A.HasFiniteVertexCell K ∧ A.IsNonposMod K ∧
        QuasiIso ((forgetToCochainComplex A.toDGA).map q) := by
  obtain ⟨K, hK, hKn, ⟨e⟩⟩ := A.nonpos_iso_of_cleared hA A.numVertices 0 (zero_add _) Y hY hYp
    (fun _ h ↦ absurd h (Nat.not_lt_zero _))
  obtain ⟨qK, hqK⟩ := (HasFiniteVertexCell.bijective_q_map A hK Y).2 e.hom
  obtain ⟨q, rfl⟩ := Quot.exists_rep qK
  have hiso : IsIso ((toHomotopyCategory A.toDGA ⋙ (quasiIsomorphisms' A.toDGA).Q).map q) := by
    have hq' : (quasiIsomorphisms' A.toDGA).Q.map ((toHomotopyCategory A.toDGA).map q) = e.hom := hqK
    change IsIso ((quasiIsomorphisms' A.toDGA).Q.map ((toHomotopyCategory A.toDGA).map q))
    rw [hq']; infer_instance
  exact ⟨K, q, hK, hKn, (isIso_q_map_toHomotopyCategory_map_iff A.toDGA q).1 hiso⟩

end PIDVertexClearing

end FiniteDirectedDGA

end IntegralARC.Lift
