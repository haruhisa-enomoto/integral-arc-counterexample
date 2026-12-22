module

public import IntegralARC.Kernel.MatrixBlockHomotopy
public import IntegralARC.Kernel.HomologicalEpiRestriction

/-! # Restricted maps out of a matrix inverse-block algebra

The matrix version of `InverseBlocksNull.lean`. For the algebra `S` of `Kernel/MatrixBlocks.lean`
and a DG `S`-module `N`, two maps `S|_B → N|_B` of DG `B`-modules that agree at `1` are
homotopic, by `Kernel/MatrixBlockHomotopy.lean`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift DifferentialGradedModule MulOpposite

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] {ι : Type} {A B : ι → Type}
  (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n)

/-- The arrows of the block quiver are old arrows or block letters. -/
def matCls : ∀ {i j : Fin n},
    @Quiver.Hom (Fin n) (matQuiver xs ys) i j ≃ (Q.Hom i j ⊕ MatArrow xs ys i j) :=
  fun {_ _} ↦ Equiv.refl _

theorem mapPath_matIncl {a b : Fin n} (q : Quiver.Path a b) :
    @Prefunctor.mapPath (Fin n) Q (Fin n) (matQuiver xs ys) (matIncl xs ys) a b q =
      @liftOld (Fin n) Q.Hom (MatArrow xs ys) (matQuiver xs ys) (matCls xs ys) a b q := by
  induction q with
  | nil => rfl
  | cons q e ih =>
    rw [@Prefunctor.mapPath_cons (Fin n) Q (Fin n) (matQuiver xs ys), ih]
    rfl

theorem matInclAlg_ofPath {a b : Fin n} (q : Quiver.Path a b) :
    matInclAlg R xs ys (ofPath ⟨a, b, q⟩) =
      @ofPath R (Fin n) _ (matQuiver xs ys)
        ⟨a, b, @liftOld (Fin n) Q.Hom (MatArrow xs ys) (matQuiver xs ys) (matCls xs ys)
          a b q⟩ := by
  refine (@mapAlgHom_ofPath (Fin n) (Fin n) Q (matQuiver xs ys) R _ _ _ (matIncl xs ys)
    (matIncl_bijective xs ys) ⟨a, b, q⟩).trans ?_
  rw [@Prefunctor.mapTotalPath_mk (Fin n) (Fin n) Q (matQuiver xs ys)]
  exact congrArg _ ((congrArg (fun p ↦ (⟨a, b, p⟩ : @Quiver.TotalPath (Fin n) (matQuiver xs ys)))
    (mapPath_matIncl xs ys q) :))

theorem matInclAlg_mem_countSpan (x : pathAlgebra R (Fin n)) :
    matInclAlg R xs ys x ∈
      @countSpan R _ n (matQuiver xs ys) Q.Hom (MatArrow xs ys) (matCls xs ys) 0 := by
  induction x using induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single p c =>
    obtain ⟨a, b, q⟩ := p
    rw [single_eq_smul_ofPath, map_smul, matInclAlg_ofPath]
    refine Submodule.smul_mem _ c (@ofPath_mem_countSpan R _ n (matQuiver xs ys) Q.Hom
      (MatArrow xs ys) (matCls xs ys) 0 a b _ ?_)
    rw [@newCount_liftOld (Fin n) Q.Hom (MatArrow xs ys) (matQuiver xs ys)]

theorem exists_matInclAlg_of_mem_countSpan {x : @pathAlgebra R (Fin n) _ (matQuiver xs ys)}
    (hx : x ∈
      @countSpan R _ n (matQuiver xs ys) Q.Hom (MatArrow xs ys) (matCls xs ys) 0) :
    ∃ y, matInclAlg R xs ys y = x := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, p⟩, hp, rfl⟩ := hu
    obtain ⟨q, rfl, -⟩ := @exists_liftOld_of_newCount_eq_zero (Fin n) Q.Hom (MatArrow xs ys)
      (matQuiver xs ys) (matCls xs ys) a b p (Nat.le_zero.mp hp)
    exact ⟨_, matInclAlg_ofPath xs ys q⟩
  | zero => exact ⟨0, map_zero _⟩
  | add u w _ _ hu hw =>
    obtain ⟨y, rfl⟩ := hu
    obtain ⟨z, rfl⟩ := hw
    exact ⟨y + z, map_add _ _ _⟩
  | smul r u _ hu =>
    obtain ⟨y, rfl⟩ := hu
    exact ⟨r • y, map_smul _ _ _⟩

attribute [local instance] dgModuleP

variable [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)]
  [∀ k, DecidableEq (B k)]
  (D : QuiverDGData R (n := n)) (σ : ∀ k, B k → A k → pathAlgebra R (Fin n))
  (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
  (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
  (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
  (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)

/-- **Restricted maps out of an inverse-block algebra that agree at `1` are homotopic.** -/
theorem matHom_homotopic
    (N : DifferentialGradedModule (matAlgebra xs ys D σ hl hr hdeg hclosed))
    (g g' : restrictScalars (matHom xs ys D σ hl hr hdeg hclosed) (regularModule _) ⟶
      restrictScalars (matHom xs ys D σ hl hr hdeg hclosed) N)
    (h1 : g.toFun (1 : (matAlgebra xs ys D σ hl hr hdeg hclosed).A) =
      g'.toFun (1 : (matAlgebra xs ys D σ hl hr hdeg hclosed).A)) :
    Homotopic g g' := by
  have hτ0 : ∀ k b a, matEntry xs ys σ k b a ∈
      @countSpan R _ n (matQuiver xs ys) Q.Hom (MatArrow xs ys) (matCls xs ys) 0 :=
    fun k b a ↦ matInclAlg_mem_countSpan xs ys (σ k b a)
  have hτdeg : ∀ k b a, matEntry xs ys σ k b a ∈
      @gradeBy R _ (Fin n) (matQuiver xs ys) ℤ _ (matDegrees xs ys D) 0 :=
    matEntry_mem xs ys D σ hdeg
  have hbd_old : ∀ {i j : Fin n} (a : Q.Hom i j),
      matBoundaries xs ys D σ ((matCls xs ys).symm (.inl a)) ∈
        @countSpan R _ n (matQuiver xs ys) Q.Hom (MatArrow xs ys) (matCls xs ys) 0 :=
    fun a ↦ matInclAlg_mem_countSpan xs ys (D.boundary a)
  have hdeg' : ∀ {i j : Fin n} (g : MatArrow xs ys i j),
      matDegrees xs ys D ((matCls xs ys).symm (.inr g)) =
        matDegree g.l := fun _ ↦ rfl
  have hbd : ∀ {i j : Fin n} (g : MatArrow xs ys i j),
      matBoundaries xs ys D σ ((matCls xs ys).symm (.inr g)) =
        @Mat.matBd R _ n (matQuiver xs ys) ι A B _ _ _ _ xs ys Q.Hom (matCls xs ys)
          (matEntry xs ys σ) g.k g.l := by
    intro i j g
    obtain ⟨k, l, rfl, rfl⟩ := g
    cases l <;> rfl
  let G : (matAlgebra xs ys D σ hl hr hdeg hclosed).A →ₗ[R] N.M := g.toFun
  let G' : (matAlgebra xs ys D σ hl hr hdeg hclosed).A →ₗ[R] N.M := g'.toFun
  let δ : (matAlgebra xs ys D σ hl hr hdeg hclosed).A →ₗ[R] N.M := G - G'
  have hmul : ∀ x c, c ∈
      @countSpan R _ n (matQuiver xs ys) Q.Hom (MatArrow xs ys) (matCls xs ys) 0 →
      δ (x * c) = op c • δ x := by
    intro x c hc
    obtain ⟨y, rfl⟩ := exists_matInclAlg_of_mem_countSpan xs ys hc
    have e1 : G (x * matInclAlg R xs ys y) = op (matInclAlg R xs ys y) • G x :=
      g.map_smul x y
    have e2 : G' (x * matInclAlg R xs ys y) = op (matInclAlg R xs ys y) • G' x :=
      g'.map_smul x y
    change G _ - G' _ = op (matInclAlg R xs ys y) • (G x - G' x)
    rw [e1, e2, smul_sub]
  have hδ := @Mat.IsRelCycle.mk R _ n (matQuiver xs ys) ι A B xs ys Q.Hom (matCls xs ys)
      (matData xs ys D σ hl hr hdeg hclosed) N δ hmul
      (fun m x hx ↦ Submodule.sub_mem _ (g.map_grading m x hx) (g'.map_grading m x hx))
      (fun x ↦ by
        have e1 : G ((matAlgebra xs ys D σ hl hr hdeg hclosed).d x) = N.d (G x) :=
          LinearMap.congr_fun g.map_d x
        have e2 : G' ((matAlgebra xs ys D σ hl hr hdeg hclosed).d x) = N.d (G' x) :=
          LinearMap.congr_fun g'.map_d x
        change G _ - G' _ = N.d (G x - G' x)
        rw [map_sub, e1, e2])
  have h0 : ∀ c ∈
      @countSpan R _ n (matQuiver xs ys) Q.Hom (MatArrow xs ys) (matCls xs ys) 0,
      δ c = 0 := by
    intro c hc
    have : δ 1 = 0 := sub_eq_zero.mpr h1
    rw [← one_mul c, hmul 1 c hc, this, smul_zero]
  obtain ⟨H, hHB, hHgr, hHd⟩ := @Mat.exists_nullHomotopy R _ n (matQuiver xs ys) ι A B _ _ _ _ xs ys
    Q.Hom (matCls xs ys) (matData xs ys D σ hl hr hdeg hclosed) N hdeg' (matEntry xs ys σ)
    hbd hτ0 hbd_old δ hτdeg hδ h0
  refine ⟨{ toLinearMap :=
              { toFun := H
                map_add' := H.map_add
                map_smul' := fun c x ↦ hHB x _ (matInclAlg_mem_countSpan xs ys c.unop) }
            map_grading := hHgr
            homotopy_eq := hHd }⟩

end IntegralARC.Kernel
