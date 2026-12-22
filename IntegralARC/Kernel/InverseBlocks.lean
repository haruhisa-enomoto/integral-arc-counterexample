module

public import IntegralARC.Lift.OrderedQuiver
public import IntegralARC.Lift.PathAlgebraMap
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Map
public import StacksFrontier.Algebra.DifferentialGraded.Module.RegularModuleRepresents

/-! # Adjoining inverse blocks to closed elements

For a family of closed degree-zero elements `aₖ ∈ e_{yₖ} P e_{xₖ}` of the path algebra of a
quiver DG presentation we adjoin four free arrows

    yₖ' : yₖ → xₖ (degree 0),   hₖ : xₖ → xₖ (−1),   κₖ : yₖ → yₖ (−1),   tₖ : xₖ → yₖ (−2)

with `d y' = 0`, `d h = y' a − 1`, `d κ = a y' − 1` and `d t = a h − κ a`. The result is again a
quiver DG presentation, on a quiver with cycles, and the old algebra maps into it.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift

/-- The four kinds of letters in an inverse block. -/
inductive BlockKind
  | inv
  | left
  | right
  | top
  deriving DecidableEq

section Blocks

variable {n : ℕ} {ι : Type} (src tgt : ι → Fin n)

/-- The source of a block letter. -/
def blockSrc (k : ι) : BlockKind → Fin n
  | .inv => tgt k
  | .left => src k
  | .right => tgt k
  | .top => src k

/-- The target of a block letter. -/
def blockTgt (k : ι) : BlockKind → Fin n
  | .inv => src k
  | .left => src k
  | .right => tgt k
  | .top => tgt k

/-- The degree of a block letter. -/
def blockDegree : BlockKind → ℤ
  | .inv => 0
  | .left => -1
  | .right => -1
  | .top => -2

/-- A block letter from `i` to `j`. -/
structure BlockArrow (i j : Fin n) where
  k : ι
  b : BlockKind
  hs : blockSrc src tgt k b = i
  ht : blockTgt src tgt k b = j

/-- The quiver with the inverse blocks adjoined. -/
@[instance_reducible] def blockQuiver [Q : Quiver.{0} (Fin n)] : Quiver.{0} (Fin n) where
  Hom i j := (Q.Hom i j) ⊕ BlockArrow src tgt i j

end Blocks

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] {ι : Type}
  (src tgt : ι → Fin n)

local notation "Q⁺" => blockQuiver src tgt
local notation "P" => pathAlgebra R (Fin n)
local notation "P⁺" => @pathAlgebra R (Fin n) _ (blockQuiver src tgt)

/-- The inclusion of the old quiver. -/
def blockIncl : @Prefunctor (Fin n) Q (Fin n) (blockQuiver src tgt) :=
  @Prefunctor.mk (Fin n) Q (Fin n) (blockQuiver src tgt) id
    (fun {X Y} a ↦ (Sum.inl a : @Quiver.Hom (Fin n) (blockQuiver src tgt) X Y))

theorem blockIncl_bijective :
    Function.Bijective (@Prefunctor.obj (Fin n) Q (Fin n) (blockQuiver src tgt) (blockIncl src tgt)) :=
  Function.bijective_id

/-- The block letter of kind `b` in block `k`, as an arrow of the enlarged quiver. -/
def blockArrow (k : ι) (b : BlockKind) :
    @Quiver.Hom (Fin n) (blockQuiver src tgt) (blockSrc src tgt k b) (blockTgt src tgt k b) :=
  Sum.inr ⟨k, b, rfl, rfl⟩

variable (R) in
/-- The inclusion of path algebras. -/
def blockInclAlg : P →ₐ[R] P⁺ :=
  @mapAlgHom (Fin n) (Fin n) Q (blockQuiver src tgt) R _ _ _ (blockIncl src tgt)
    (blockIncl_bijective src tgt)

theorem blockInclAlg_vertexIdempotent (v : Fin n) :
    blockInclAlg R src tgt (vertexIdempotent R v) = @vertexIdempotent R (Fin n) _ Q⁺ v :=
  @mapAlgHom_vertexIdempotent (Fin n) (Fin n) Q (blockQuiver src tgt) R _ _ _ (blockIncl src tgt)
    (blockIncl_bijective src tgt) v

theorem blockInclAlg_ofArrow {i j : Fin n} (a : i ⟶ j) :
    blockInclAlg R src tgt (ofArrow a) =
      @ofArrow R (Fin n) _ Q⁺ i j (Sum.inl a) :=
  @mapAlgHom_ofArrow (Fin n) (Fin n) Q (blockQuiver src tgt) R _ _ _ (blockIncl src tgt)
    (blockIncl_bijective src tgt) i j a

variable (D : QuiverDGData R (n := n)) (σ : ι → pathAlgebra R (Fin n))
  (hl : ∀ k, vertexIdempotent R (tgt k) * σ k = σ k)
  (hr : ∀ k, σ k * vertexIdempotent R (src k) = σ k)

/-- A block generator, as an element of the enlarged path algebra. -/
abbrev blockGen (k : ι) (b : BlockKind) : P⁺ :=
  @ofArrow R (Fin n) _ Q⁺ _ _ (blockArrow src tgt k b)

/-- The inverted element, in the enlarged path algebra. -/
abbrev invertedGen (k : ι) : P⁺ :=
  blockInclAlg R src tgt (σ k)

/-- The boundary of a block letter. -/
def blockBoundary (k : ι) : BlockKind → P⁺
  | .inv => 0
  | .left => blockGen src tgt k .inv * invertedGen src tgt σ k -
      @vertexIdempotent R (Fin n) _ Q⁺ (src k)
  | .right => invertedGen src tgt σ k * blockGen src tgt k .inv -
      @vertexIdempotent R (Fin n) _ Q⁺ (tgt k)
  | .top => invertedGen src tgt σ k * blockGen src tgt k .left -
      blockGen src tgt k .right * invertedGen src tgt σ k

/-- The degrees of the enlarged quiver. -/
def blockDegrees : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q⁺ i j → ℤ
  | _, _, Sum.inl a => D.degree a
  | _, _, Sum.inr β => blockDegree β.b

/-- The boundaries of the enlarged quiver. -/
def blockBoundaries : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q⁺ i j → P⁺
  | _, _, Sum.inl a => blockInclAlg R src tgt (D.boundary a)
  | _, _, Sum.inr β => blockBoundary src tgt σ β.k β.b

local notation "e⁺" => @vertexIdempotent R (Fin n) _ (blockQuiver src tgt)

section units

variable (k : ι)

theorem blockGen_inv_l : e⁺ (src k) * blockGen src tgt k .inv = blockGen src tgt k .inv :=
  @vertexIdempotent_mul_ofArrow_self R (Fin n) _ (blockQuiver src tgt) _ _ _
theorem blockGen_inv_r : blockGen src tgt k .inv * e⁺ (tgt k) = blockGen src tgt k .inv :=
  @ofArrow_mul_vertexIdempotent_self R (Fin n) _ (blockQuiver src tgt) _ _ _
theorem blockGen_left_l : e⁺ (src k) * blockGen src tgt k .left = blockGen src tgt k .left :=
  @vertexIdempotent_mul_ofArrow_self R (Fin n) _ (blockQuiver src tgt) _ _ _
theorem blockGen_left_r : blockGen src tgt k .left * e⁺ (src k) = blockGen src tgt k .left :=
  @ofArrow_mul_vertexIdempotent_self R (Fin n) _ (blockQuiver src tgt) _ _ _
theorem blockGen_right_l : e⁺ (tgt k) * blockGen src tgt k .right = blockGen src tgt k .right :=
  @vertexIdempotent_mul_ofArrow_self R (Fin n) _ (blockQuiver src tgt) _ _ _
theorem blockGen_right_r : blockGen src tgt k .right * e⁺ (tgt k) = blockGen src tgt k .right :=
  @ofArrow_mul_vertexIdempotent_self R (Fin n) _ (blockQuiver src tgt) _ _ _
theorem blockGen_top_l : e⁺ (tgt k) * blockGen src tgt k .top = blockGen src tgt k .top :=
  @vertexIdempotent_mul_ofArrow_self R (Fin n) _ (blockQuiver src tgt) _ _ _
theorem blockGen_top_r : blockGen src tgt k .top * e⁺ (src k) = blockGen src tgt k .top :=
  @ofArrow_mul_vertexIdempotent_self R (Fin n) _ (blockQuiver src tgt) _ _ _
include hl in
theorem invertedGen_l : e⁺ (tgt k) * invertedGen src tgt σ k = invertedGen src tgt σ k := by
  rw [← blockInclAlg_vertexIdempotent, ← map_mul, hl]
include hr in
theorem invertedGen_r : invertedGen src tgt σ k * e⁺ (src k) = invertedGen src tgt σ k := by
  rw [← blockInclAlg_vertexIdempotent, ← map_mul, hr]

end units

include hl in
theorem blockBoundary_left (k : ι) (b : BlockKind) :
    e⁺ (blockTgt src tgt k b) * blockBoundary src tgt σ k b = blockBoundary src tgt σ k b := by
  cases b <;> simp only [blockBoundary, blockTgt, mul_zero, mul_sub, ← mul_assoc,
    blockGen_inv_l, blockGen_right_l, invertedGen_l src tgt σ hl,
    @vertexIdempotent_mul_self R (Fin n) _ (blockQuiver src tgt)]

include hr in
theorem blockBoundary_right (k : ι) (b : BlockKind) :
    blockBoundary src tgt σ k b * e⁺ (blockSrc src tgt k b) = blockBoundary src tgt σ k b := by
  cases b <;> simp only [blockBoundary, blockSrc, zero_mul, sub_mul, mul_assoc,
    blockGen_inv_r, blockGen_left_r, invertedGen_r src tgt σ hr,
    @vertexIdempotent_mul_self R (Fin n) _ (blockQuiver src tgt)]

include hl in
theorem blockBoundaries_left {i j : Fin n} (a : @Quiver.Hom (Fin n) Q⁺ i j) :
    e⁺ j * blockBoundaries src tgt D σ a = blockBoundaries src tgt D σ a := by
  rcases a with a | ⟨k, b, rfl, rfl⟩
  · change e⁺ j * blockInclAlg R src tgt (D.boundary a) = blockInclAlg R src tgt (D.boundary a)
    rw [← blockInclAlg_vertexIdempotent, ← map_mul, D.boundary_left]
  · exact blockBoundary_left src tgt σ hl k b

include hr in
theorem blockBoundaries_right {i j : Fin n} (a : @Quiver.Hom (Fin n) Q⁺ i j) :
    blockBoundaries src tgt D σ a * e⁺ i = blockBoundaries src tgt D σ a := by
  rcases a with a | ⟨k, b, rfl, rfl⟩
  · change blockInclAlg R src tgt (D.boundary a) * e⁺ i = blockInclAlg R src tgt (D.boundary a)
    rw [← blockInclAlg_vertexIdempotent, ← map_mul, D.boundary_right]
  · exact blockBoundary_right src tgt σ hr k b

variable (hdeg : ∀ k, σ k ∈ gradeBy R D.degree 0)
  (hclosed : ∀ k, liftDerivation R D.degree D.boundary (σ k) = 0)

local notation "G⁺" => @gradeBy R _ (Fin n) (blockQuiver src tgt) ℤ _ (blockDegrees src tgt D)

include hdeg in
theorem invertedGen_mem (k : ι) : invertedGen src tgt σ k ∈ G⁺ 0 :=
  map_mem_gradeBy R Q (blockQuiver src tgt) D.degree (blockDegrees src tgt D)
    (fun a ↦ Sum.inl a) (fun _ ↦ rfl) (blockInclAlg R src tgt)
    (blockInclAlg_vertexIdempotent src tgt) (blockInclAlg_ofArrow src tgt) (hdeg k)

theorem blockGen_mem (k : ι) (b : BlockKind) : blockGen src tgt k b ∈ G⁺ (blockDegree b) :=
  @ofArrow_mem_gradeBy R _ (Fin n) (blockQuiver src tgt) ℤ _ (blockDegrees src tgt D) _ _
    (blockArrow src tgt k b)

theorem vertex_mem (v : Fin n) : e⁺ v ∈ G⁺ 0 :=
  @vertexIdempotent_mem_gradeBy_zero R _ (Fin n) (blockQuiver src tgt) ℤ _
    (blockDegrees src tgt D) v

theorem mul_mem_G {x y : P⁺} {a b c : ℤ} (hx : x ∈ G⁺ a) (hy : y ∈ G⁺ b) (h : a + b = c) :
    x * y ∈ G⁺ c := by
  subst h
  apply @gradeBy_mul_gradeBy_le R (Fin n) _ (blockQuiver src tgt) ℤ _ (blockDegrees src tgt D) _ a b
  exact Submodule.mul_mem_mul hx hy

include hdeg in
theorem blockBoundary_mem (k : ι) (b : BlockKind) :
    blockBoundary src tgt σ k b ∈ G⁺ (blockDegree b + 1) := by
  have ha := invertedGen_mem src tgt D σ hdeg k
  have hg := blockGen_mem src tgt D k
  cases b
  · exact Submodule.zero_mem _
  · exact Submodule.sub_mem _ (mul_mem_G src tgt D (hg .inv) ha rfl) (vertex_mem src tgt D _)
  · exact Submodule.sub_mem _ (mul_mem_G src tgt D ha (hg .inv) rfl) (vertex_mem src tgt D _)
  · exact Submodule.sub_mem _ (mul_mem_G src tgt D ha (hg .left) rfl)
      (mul_mem_G src tgt D (hg .right) ha rfl)

include hdeg in
theorem blockBoundaries_mem {i j : Fin n} (a : @Quiver.Hom (Fin n) Q⁺ i j) :
    blockBoundaries src tgt D σ a ∈ G⁺ (blockDegrees src tgt D a + 1) := by
  rcases a with a | ⟨k, b, rfl, rfl⟩
  · exact map_mem_gradeBy R Q (blockQuiver src tgt) D.degree (blockDegrees src tgt D)
      (fun a ↦ Sum.inl a) (fun _ ↦ rfl) (blockInclAlg R src tgt)
      (blockInclAlg_vertexIdempotent src tgt) (blockInclAlg_ofArrow src tgt) (D.boundary_degree a)
  · exact blockBoundary_mem src tgt D σ hdeg k b

/-- The differential of the enlarged algebra. -/
abbrev blockD : P⁺ →ₗ[R] P⁺ :=
  @liftDerivation R _ (Fin n) (blockQuiver src tgt) (blockDegrees src tgt D)
    (blockBoundaries src tgt D σ)

include hl hr in
theorem blockD_incl (x : P) :
    blockD src tgt D σ (blockInclAlg R src tgt x) =
      blockInclAlg R src tgt (liftDerivation R D.degree D.boundary x) :=
  liftDerivation_map R Q (blockQuiver src tgt) D.degree (blockDegrees src tgt D) D.boundary
    (blockBoundaries src tgt D σ) D.boundary_left D.boundary_right
    (blockBoundaries_left src tgt D σ hl) (blockBoundaries_right src tgt D σ hr) (fun a ↦ Sum.inl a)
    (fun _ ↦ rfl) (blockInclAlg R src tgt) (blockInclAlg_vertexIdempotent src tgt)
    (blockInclAlg_ofArrow src tgt) (fun _ ↦ rfl) x

include hr in
theorem blockD_gen (k : ι) (b : BlockKind) :
    blockD src tgt D σ (blockGen src tgt k b) = blockBoundary src tgt σ k b :=
  @liftDerivation_ofArrow R _ (Fin n) (blockQuiver src tgt) _ (blockDegrees src tgt D)
    (blockBoundaries src tgt D σ) (blockBoundaries_right src tgt D σ hr) _ _ (blockArrow src tgt k b)

include hclosed hl hr in
theorem blockD_inverted (k : ι) : blockD src tgt D σ (invertedGen src tgt σ k) = 0 := by
  rw [blockD_incl src tgt D σ hl hr, hclosed, map_zero]

theorem blockD_vertex (v : Fin n) : blockD src tgt D σ (e⁺ v) = 0 :=
  @liftDerivation_vertexIdempotent R _ (Fin n) (blockQuiver src tgt) _ (blockDegrees src tgt D)
    (blockBoundaries src tgt D σ) v

include hl hr in
theorem blockD_mul {m : ℤ} {x : P⁺} (hx : x ∈ G⁺ m) (y : P⁺) :
    blockD src tgt D σ (x * y) =
      blockD src tgt D σ x * y + m.negOnePow • (x * blockD src tgt D σ y) :=
  @liftDerivation_mul R _ (Fin n) (blockQuiver src tgt) _ (blockDegrees src tgt D)
    (blockBoundaries src tgt D σ) (blockBoundaries_left src tgt D σ hl)
    (blockBoundaries_right src tgt D σ hr) m x hx y

include hdeg hclosed hl hr in
theorem blockD_blockBoundary (k : ι) (b : BlockKind) :
    blockD src tgt D σ (blockBoundary src tgt σ k b) = 0 := by
  have ha := invertedGen_mem src tgt D σ hdeg k
  have hg := blockGen_mem src tgt D k
  have hda := blockD_inverted src tgt D σ hl hr hclosed k
  cases b
  · exact map_zero _
  · simp only [blockBoundary, map_sub, blockD_mul src tgt D σ hl hr (hg .inv), blockD_gen src tgt D σ hr, hda,
      blockD_vertex, zero_mul, mul_zero, smul_zero, add_zero, sub_zero]
  · simp only [blockBoundary, map_sub, blockD_mul src tgt D σ hl hr ha, blockD_gen src tgt D σ hr, hda,
      blockD_vertex, zero_mul, mul_zero, smul_zero, zero_add, sub_zero]
  · simp only [blockBoundary, map_sub, blockD_mul src tgt D σ hl hr ha, blockD_mul src tgt D σ hl hr (hg .right),
      blockD_gen src tgt D σ hr, hda, zero_mul, mul_zero, smul_zero, zero_add, add_zero, Int.negOnePow_zero,
      one_smul, mul_sub, sub_mul, ← mul_assoc, invertedGen_l src tgt σ hl, invertedGen_r src tgt σ hr]
    simp only [mul_assoc, sub_self]

include hdeg hclosed hl hr in
theorem blockBoundaries_closed {i j : Fin n} (a : @Quiver.Hom (Fin n) Q⁺ i j) :
    blockD src tgt D σ (blockBoundaries src tgt D σ a) = 0 := by
  rcases a with a | ⟨k, b, rfl, rfl⟩
  · change blockD src tgt D σ (blockInclAlg R src tgt (D.boundary a)) = 0
    rw [blockD_incl src tgt D σ hl hr, D.boundary_closed, map_zero]
  · exact blockD_blockBoundary src tgt D σ hl hr hdeg hclosed k b

/-- The quiver DG presentation with the inverse blocks adjoined. -/
def blockData : @QuiverDGData R _ n (blockQuiver src tgt) :=
  @QuiverDGData.mk R _ n (blockQuiver src tgt) (blockDegrees src tgt D)
    (blockBoundaries src tgt D σ) (blockBoundaries_left src tgt D σ hl)
    (blockBoundaries_right src tgt D σ hr) (blockBoundaries_mem src tgt D σ hdeg)
    (blockBoundaries_closed src tgt D σ hl hr hdeg hclosed)

/-- The algebra with the inverse blocks adjoined. -/
abbrev blockAlgebra : DifferentialGradedAlgebra R :=
  @QuiverDGData.algebra R _ n (blockQuiver src tgt) (blockData src tgt D σ hl hr hdeg hclosed)

/-- The map from the old algebra to the algebra with the inverse blocks adjoined. -/
def blockHom : D.algebra.Hom (blockAlgebra src tgt D σ hl hr hdeg hclosed) where
  toAlgebraHom := blockInclAlg R src tgt
  map_grading _ _ ha := map_mem_gradeBy R Q (blockQuiver src tgt) D.degree
    (blockDegrees src tgt D) (fun a ↦ Sum.inl a) (fun _ ↦ rfl) (blockInclAlg R src tgt)
    (blockInclAlg_vertexIdempotent src tgt) (blockInclAlg_ofArrow src tgt) ha
  map_d x := (blockD_incl src tgt D σ hl hr x).symm

end IntegralARC.Kernel
