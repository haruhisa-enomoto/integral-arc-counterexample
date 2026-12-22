module

public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Derivation
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.OfArrows
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading

/-! # Maps of path algebras commute with lifted derivations

Let `Φ` be an algebra map between two path algebras on the same vertices, fixing the vertex
idempotents and sending each arrow to an arrow of the same weight. If `Φ` carries the boundary
of each arrow to the boundary of its image, then `Φ` commutes with the two lifted derivations.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open TauCeti TauCeti.PathAlgebra

variable (k : Type) [CommRing k] {V : Type} [Finite V] (Q₁ Q₂ : Quiver V)
variable (wt₁ : ∀ {i j : V}, @Quiver.Hom V Q₁ i j → ℤ) (wt₂ : ∀ {i j : V}, @Quiver.Hom V Q₂ i j → ℤ)
variable (f₁ : ∀ {i j : V}, @Quiver.Hom V Q₁ i j → @pathAlgebra k V _ Q₁)
  (f₂ : ∀ {i j : V}, @Quiver.Hom V Q₂ i j → @pathAlgebra k V _ Q₂)
variable (hl₁ : ∀ {i j : V} (e : @Quiver.Hom V Q₁ i j),
    @vertexIdempotent k V _ Q₁ j * f₁ e = f₁ e)
  (hf₁ : ∀ {i j : V} (e : @Quiver.Hom V Q₁ i j),
    f₁ e * @vertexIdempotent k V _ Q₁ i = f₁ e)
  (hl₂ : ∀ {i j : V} (e : @Quiver.Hom V Q₂ i j),
    @vertexIdempotent k V _ Q₂ j * f₂ e = f₂ e)
  (hf₂ : ∀ {i j : V} (e : @Quiver.Hom V Q₂ i j),
    f₂ e * @vertexIdempotent k V _ Q₂ i = f₂ e)
variable (φ : ∀ {i j : V}, @Quiver.Hom V Q₁ i j → @Quiver.Hom V Q₂ i j)
  (hwt : ∀ {i j : V} (e : @Quiver.Hom V Q₁ i j), wt₂ (φ e) = wt₁ e)
  (Φ : @pathAlgebra k V _ Q₁ →ₐ[k] @pathAlgebra k V _ Q₂)
  (hΦv : ∀ v : V, Φ (@vertexIdempotent k V _ Q₁ v) = @vertexIdempotent k V _ Q₂ v)
  (hΦa : ∀ {i j : V} (e : @Quiver.Hom V Q₁ i j), Φ (@ofArrow k V _ Q₁ _ _ e) =
    @ofArrow k V _ Q₂ _ _ (φ e))
  (hb : ∀ {i j : V} (e : @Quiver.Hom V Q₁ i j), f₂ (φ e) = Φ (f₁ e))

include hl₁ hf₁ hl₂ hf₂ hwt hΦv hΦa hb in
/-- An arrow-preserving map of path algebras commutes with the lifted derivations. -/
theorem liftDerivation_map (x : @pathAlgebra k V _ Q₁) :
    @liftDerivation k _ V Q₂ wt₂ f₂ (Φ x) = Φ (@liftDerivation k _ V Q₁ wt₁ f₁ x) := by
  let := Q₁
  have hpath : ∀ {a b : V} (p : Quiver.Path a b),
      @liftDerivation k _ V Q₂ wt₂ f₂ (Φ (@ofPath k V _ Q₁ ⟨a, b, p⟩)) =
        Φ (@liftDerivation k _ V Q₁ wt₁ f₁ (@ofPath k V _ Q₁ ⟨a, b, p⟩)) := by
    intro a b p
    induction p with
    | nil =>
      have h := @vertexIdempotent_eq_ofPath k V _ Q₁ a
      rw [← h, hΦv, liftDerivation_vertexIdempotent, liftDerivation_vertexIdempotent, map_zero]
    | @cons c d p e ih =>
      rw [← @ofArrow_mul_ofPath k V _ Q₁ a c d e p, map_mul, hΦa,
        @liftDerivation_ofArrow_mul k _ V Q₂ _ wt₂ f₂ hl₂ hf₂ _ _ (φ e),
        @liftDerivation_ofArrow_mul k _ V Q₁ _ wt₁ f₁ hl₁ hf₁ _ _ e, ih, hb, hwt,
        map_add, map_mul, Units.smul_def, Units.smul_def, map_zsmul, map_mul, hΦa]
  induction x using induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single x c =>
    rw [single_eq_smul_ofPath, map_smul, map_smul, map_smul, map_smul, hpath]

include hwt hΦv hΦa in
/-- A weight-preserving map of path algebras preserves the grading. -/
theorem map_mem_gradeBy {m : ℤ} {x : @pathAlgebra k V _ Q₁}
    (hx : x ∈ @gradeBy k _ V Q₁ ℤ _ wt₁ m) : Φ x ∈ @gradeBy k _ V Q₂ ℤ _ wt₂ m := by
  let := Q₁
  have hpath : ∀ {a b : V} (p : Quiver.Path a b),
      Φ (@ofPath k V _ Q₁ ⟨a, b, p⟩) ∈ @gradeBy k _ V Q₂ ℤ _ wt₂ (p.addWeight wt₁) := by
    intro a b p
    induction p with
    | nil =>
      have h := @vertexIdempotent_eq_ofPath k V _ Q₁ a
      rw [← h, hΦv, Quiver.Path.addWeight_nil, vertexIdempotent_eq_ofPath]
      exact @ofPath_mem_gradeBy_of_addWeight k _ V Q₂ ℤ _ wt₂ 0 ⟨a, a, @Quiver.Path.nil V Q₂ a⟩ (by simp)
    | @cons c d p e ih =>
      rw [← @ofArrow_mul_ofPath k V _ Q₁ a c d e p, map_mul, hΦa, Quiver.Path.addWeight_cons,
        add_comm]
      have he := @ofArrow_mem_gradeBy k _ V Q₂ ℤ _ wt₂ _ _ (φ e)
      rw [hwt] at he
      exact (@gradeBy_mul_gradeBy_le k V _ Q₂ ℤ _ wt₂ _ _ _) (Submodule.mul_mem_mul he ih)
  rw [gradeBy_eq_span_image_basis] at hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, hy, rfl⟩
    rw [coe_pathAlgebraBasis]
    have h := hpath y.2.2
    rwa [hy] at h
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha

end IntegralARC.Lift
