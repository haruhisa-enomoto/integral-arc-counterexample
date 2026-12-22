module

public import IntegralARC.Kernel.MatrixBlocksNull
public import IntegralARC.Kernel.WeightedProjective

/-! # Adjoining matrix inverse blocks to a weighted presentation is a homological epimorphism

The matrix version of `InverseBlocksEpi.lean`. Let `wt` weight the old presentation and let `M k`
bound the weights of the paths in all entries of `σ k`. The block entries get the weights
`y′ ↦ 1`, `h, κ ↦ M k + 2`, `t ↦ 2 M k + 3`, so the block presentation is weighted again, and
`matHom` is a homological epimorphism.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift DifferentialGradedModule

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] {ι : Type} {A B : ι → Type}
  (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n) (wt : ∀ {i j : Fin n}, (i ⟶ j) → ℕ) (M : ι → ℕ)

/-- The weight of a block letter. -/
def matLetterWt {A B : Type} (m : ℕ) : MatLetter A B → ℕ
  | .inv _ _ => 1
  | .left _ _ => m + 2
  | .right _ _ => m + 2
  | .top _ _ => 2 * m + 3

/-- The weights of the block quiver. -/
def matWt : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) (matQuiver xs ys) i j → ℕ
  | _, _, Sum.inl a => wt a
  | _, _, Sum.inr β => matLetterWt (M β.k) β.l

theorem addWeight_liftOld_matWt {a b : Fin n} (q : Quiver.Path a b) :
    @Quiver.Path.addWeight (Fin n) (matQuiver xs ys) ℕ _ (matWt xs ys wt M) a b
      (@liftOld (Fin n) Q.Hom (MatArrow xs ys) (matQuiver xs ys) (matCls xs ys) a b q) =
      q.addWeight wt := by
  induction q with
  | nil =>
    rw [@liftOld_nil (Fin n) Q.Hom (MatArrow xs ys) (matQuiver xs ys) (matCls xs ys),
      @Quiver.Path.addWeight_nil (Fin n) (matQuiver xs ys), Quiver.Path.addWeight_nil]
  | cons q e ih =>
    rw [@liftOld_cons (Fin n) Q.Hom (MatArrow xs ys) (matQuiver xs ys) (matCls xs ys),
      @Quiver.Path.addWeight_cons (Fin n) (matQuiver xs ys), ih, Quiver.Path.addWeight_cons]
    rfl

theorem matInclAlg_mem_ltSpan {K : ℕ} {x : pathAlgebra R (Fin n)} (hx : x ∈ ltSpan R wt K) :
    matInclAlg R xs ys x ∈
      @ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) K := by
  induction hx using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨a, b, q⟩, hq, rfl⟩ := hu
    change q.addWeight wt < K at hq
    dsimp only
    rw [matInclAlg_ofPath]
    refine @ofPath_mem_ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) K a b _ ?_
    rwa [addWeight_liftOld_matWt]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | smul r u _ hu => rw [map_smul]; exact Submodule.smul_mem _ r hu

theorem addWeight_matArrow (k : ι) (l : MatLetter (A k) (B k)) :
    @Quiver.Path.addWeight (Fin n) (matQuiver xs ys) ℕ _ (matWt xs ys wt M) _ _
      (@Quiver.Hom.toPath (Fin n) (matQuiver xs ys) _ _ (matArrow xs ys k l)) =
      matLetterWt (M k) l := by
  rw [show @Quiver.Hom.toPath (Fin n) (matQuiver xs ys) _ _ (matArrow xs ys k l) =
      @Quiver.Path.cons (Fin n) (matQuiver xs ys) _ _ _
        (@Quiver.Path.nil (Fin n) (matQuiver xs ys) _) (matArrow xs ys k l)
      from rfl, @Quiver.Path.addWeight_cons (Fin n) (matQuiver xs ys),
    @Quiver.Path.addWeight_nil (Fin n) (matQuiver xs ys), zero_add]
  rfl

theorem matGen_mul_mem_ltSpan (k : ι) (l : MatLetter (A k) (B k)) {K : ℕ}
    {x : @pathAlgebra R (Fin n) _ (matQuiver xs ys)}
    (hx : x ∈ @ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) K) :
    matGen xs ys k l * x ∈
      @ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) (matLetterWt (M k) l + K) := by
  have h := @ofPath_mul_mem_ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) K _ _
    (@Quiver.Hom.toPath (Fin n) (matQuiver xs ys) _ _ (matArrow xs ys k l)) x hx
  rwa [addWeight_matArrow, ← @ofArrow_eq_ofPath R (Fin n) _ (matQuiver xs ys)] at h

theorem mul_matGen_mem_ltSpan (k : ι) (l : MatLetter (A k) (B k)) {K : ℕ}
    {x : @pathAlgebra R (Fin n) _ (matQuiver xs ys)}
    (hx : x ∈ @ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) K) :
    x * matGen xs ys k l ∈
      @ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) (K + matLetterWt (M k) l) := by
  have h := @mul_ofPath_mem_ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) K _ _
    (@Quiver.Hom.toPath (Fin n) (matQuiver xs ys) _ _ (matArrow xs ys k l)) x hx
  rwa [addWeight_matArrow, ← @ofArrow_eq_ofPath R (Fin n) _ (matQuiver xs ys)] at h

theorem mat_e_mem_ltSpan {K : ℕ} (v : Fin n) (hK : 0 < K) :
    @vertexIdempotent R (Fin n) _ (matQuiver xs ys) v ∈
      @ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) K := by
  rw [@vertexIdempotent_eq_ofPath R (Fin n) _ (matQuiver xs ys)]
  exact @ofPath_mem_ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) K v v _
    (by rw [@Quiver.Path.addWeight_nil (Fin n) (matQuiver xs ys)]; exact hK)

variable [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)]
  [∀ k, DecidableEq (B k)]
  (D : QuiverDGData R (n := n)) (σ : ∀ k, B k → A k → pathAlgebra R (Fin n))
  (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
  (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
  (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
  (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)

/-- **Blocks keep a presentation weighted.** -/
theorem isWeighted_matData (hw : IsWeighted R wt D) (hM : ∀ k b a, σ k b a ∈ ltSpan R wt (M k + 1)) :
    @IsWeighted R _ n (matQuiver xs ys) (matWt xs ys wt M)
      (matData xs ys D σ hl hr hdeg hclosed) := by
  intro i j e
  have hτ : ∀ k b a, matEntry xs ys σ k b a ∈
      @ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) (M k + 1) :=
    fun k b a ↦ matInclAlg_mem_ltSpan xs ys wt M (hM k b a)
  have hite : ∀ k (p : Prop) [Decidable p] v,
      (if p then @vertexIdempotent R (Fin n) _ (matQuiver xs ys) v else 0) ∈
        @ltSpan R _ n (matQuiver xs ys) (matWt xs ys wt M) (M k + 2) := fun k p _ v ↦ by
    split_ifs
    · exact mat_e_mem_ltSpan xs ys wt M _ (by omega)
    · exact Submodule.zero_mem _
  rcases e with a | ⟨k, l, rfl, rfl⟩
  · exact matInclAlg_mem_ltSpan xs ys wt M (hw a)
  · change matBoundary xs ys σ k l ∈ _
    cases l with
    | inv a b => exact Submodule.zero_mem _
    | left a a' =>
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun b _ ↦ ?_) (hite k _ _)
      exact (@ltSpan_mono R _ n (matQuiver xs ys) (matWt xs ys wt M) _ _
        (by change 1 + (M k + 1) ≤ M k + 2; omega))
        (matGen_mul_mem_ltSpan xs ys wt M k (.inv a b) (hτ k b a'))
    | right b b' =>
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun a _ ↦ ?_) (hite k _ _)
      exact (@ltSpan_mono R _ n (matQuiver xs ys) (matWt xs ys wt M) _ _
        (by change M k + 1 + 1 ≤ M k + 2; omega))
        (mul_matGen_mem_ltSpan xs ys wt M k (.inv a b') (hτ k b a))
    | top b a =>
      refine Submodule.sub_mem _ (Submodule.sum_mem _ fun a' _ ↦ ?_)
        (Submodule.sum_mem _ fun b' _ ↦ ?_)
      · exact (@ltSpan_mono R _ n (matQuiver xs ys) (matWt xs ys wt M) _ _
          (by change M k + 1 + (M k + 2) ≤ 2 * M k + 3; omega))
          (mul_matGen_mem_ltSpan xs ys wt M k (.left a' a) (hτ k b a'))
      · exact (@ltSpan_mono R _ n (matQuiver xs ys) (matWt xs ys wt M) _ _
          (by change M k + 2 + (M k + 1) ≤ 2 * M k + 3; omega))
          (matGen_mul_mem_ltSpan xs ys wt M k (.right b b') (hτ k b' a))

/-- **Adjoining inverse blocks to a weighted presentation is a homological epimorphism.** -/
theorem isHomologicalEpi_matHom (hw : IsWeighted R wt D)
    (hM : ∀ k b a, σ k b a ∈ ltSpan R wt (M k + 1)) :
    IsHomologicalEpi (matHom xs ys D σ hl hr hdeg hclosed) := by
  refine isHomologicalEpi_of_restriction _ ?_ (matHom_homotopic xs ys D σ hl hr hdeg hclosed)
  exact @leftOrthogonal_restrictScalars_of_isWeighted R _ n (matQuiver xs ys) Q.Hom
    (MatArrow xs ys) (matCls xs ys) (matWt xs ys wt M)
    (matData xs ys D σ hl hr hdeg hclosed) D (matHom xs ys D σ hl hr hdeg hclosed)
    (fun q ↦ matInclAlg_ofPath xs ys q) (fun _ ↦ rfl)
    (isWeighted_matData xs ys wt M D σ hl hr hdeg hclosed hw hM)

end IntegralARC.Kernel
