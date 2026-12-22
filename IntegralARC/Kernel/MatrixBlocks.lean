module

public import IntegralARC.Kernel.InverseBlocks

/-! # Adjoining inverse blocks to closed matrices

For a family of closed degree-zero matrices `σₖ : ⊕_{a ∈ Aₖ} x_a → ⊕_{b ∈ Bₖ} y_b` over the path
algebra of a quiver DG presentation, with entries `σₖ(b, a) ∈ e_{y_b} P e_{x_a}`, we adjoin the
entries of four free matrices

    y′(a, b) : y_b → x_a (degree 0),      h(a, a′) : x_{a′} → x_a (−1),
    κ(b, b′) : y_{b′} → y_b (−1),         t(b, a) : x_a → y_b (−2),

with `d y′ = 0`, `d h = y′σ − 1`, `d κ = σy′ − 1` and `d t = σh − κσ`. For one-element index sets
these are the inverse blocks of `InverseBlocks.lean`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift

/-- The entries of the four matrices of an inverse block, with their indices. -/
inductive MatLetter (A B : Type)
  | inv (a : A) (b : B)
  | left (a a' : A)
  | right (b b' : B)
  | top (b : B) (a : A)
  deriving DecidableEq

section Blocks

variable {n : ℕ} {ι : Type} {A B : ι → Type} (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n)

/-- The source of a block entry. -/
def matSrc (k : ι) : MatLetter (A k) (B k) → Fin n
  | .inv _ b => ys k b
  | .left _ a' => xs k a'
  | .right _ b' => ys k b'
  | .top _ a => xs k a

/-- The target of a block entry. -/
def matTgt (k : ι) : MatLetter (A k) (B k) → Fin n
  | .inv a _ => xs k a
  | .left a _ => xs k a
  | .right b _ => ys k b
  | .top b _ => ys k b

/-- The degree of a block entry. -/
def matDegree {A B : Type} : MatLetter A B → ℤ
  | .inv _ _ => 0
  | .left _ _ => -1
  | .right _ _ => -1
  | .top _ _ => -2

/-- A block entry from `i` to `j`. -/
structure MatArrow (i j : Fin n) where
  k : ι
  l : MatLetter (A k) (B k)
  hs : matSrc xs ys k l = i
  ht : matTgt xs ys k l = j

/-- The quiver with the matrix inverse blocks adjoined. -/
@[instance_reducible] def matQuiver [Q : Quiver.{0} (Fin n)] : Quiver.{0} (Fin n) where
  Hom i j := (Q.Hom i j) ⊕ MatArrow xs ys i j

end Blocks

variable {R : Type} [CommRing R] {n : ℕ} [Q : Quiver.{0} (Fin n)] {ι : Type} {A B : ι → Type}
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  (xs : ∀ k, A k → Fin n) (ys : ∀ k, B k → Fin n)

local notation "Q⁺" => matQuiver xs ys
local notation "P" => pathAlgebra R (Fin n)
local notation "P⁺" => @pathAlgebra R (Fin n) _ (matQuiver xs ys)

/-- The inclusion of the old quiver. -/
def matIncl : @Prefunctor (Fin n) Q (Fin n) (matQuiver xs ys) :=
  @Prefunctor.mk (Fin n) Q (Fin n) (matQuiver xs ys) id
    (fun {X Y} a ↦ (Sum.inl a : @Quiver.Hom (Fin n) (matQuiver xs ys) X Y))

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem matIncl_bijective :
    Function.Bijective (@Prefunctor.obj (Fin n) Q (Fin n) (matQuiver xs ys) (matIncl xs ys)) :=
  Function.bijective_id

/-- A block entry, as an arrow of the enlarged quiver. -/
def matArrow (k : ι) (l : MatLetter (A k) (B k)) :
    @Quiver.Hom (Fin n) (matQuiver xs ys) (matSrc xs ys k l) (matTgt xs ys k l) :=
  Sum.inr ⟨k, l, rfl, rfl⟩

variable (R) in
/-- The inclusion of path algebras. -/
def matInclAlg : P →ₐ[R] P⁺ :=
  @mapAlgHom (Fin n) (Fin n) Q (matQuiver xs ys) R _ _ _ (matIncl xs ys) (matIncl_bijective xs ys)

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem matInclAlg_vertexIdempotent (v : Fin n) :
    matInclAlg R xs ys (vertexIdempotent R v) = @vertexIdempotent R (Fin n) _ Q⁺ v :=
  @mapAlgHom_vertexIdempotent (Fin n) (Fin n) Q (matQuiver xs ys) R _ _ _ (matIncl xs ys)
    (matIncl_bijective xs ys) v

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem matInclAlg_ofArrow {i j : Fin n} (a : i ⟶ j) :
    matInclAlg R xs ys (ofArrow a) = @ofArrow R (Fin n) _ Q⁺ i j (Sum.inl a) :=
  @mapAlgHom_ofArrow (Fin n) (Fin n) Q (matQuiver xs ys) R _ _ _ (matIncl xs ys)
    (matIncl_bijective xs ys) i j a

variable (D : QuiverDGData R (n := n)) (σ : ∀ k, B k → A k → pathAlgebra R (Fin n))
  (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
  (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)

/-- A block entry, as an element of the enlarged path algebra. -/
abbrev matGen (k : ι) (l : MatLetter (A k) (B k)) : P⁺ :=
  @ofArrow R (Fin n) _ Q⁺ _ _ (matArrow xs ys k l)

/-- An entry of the inverted matrix, in the enlarged path algebra. -/
abbrev matEntry (k : ι) (b : B k) (a : A k) : P⁺ :=
  matInclAlg R xs ys (σ k b a)

local notation "e⁺" => @vertexIdempotent R (Fin n) _ (matQuiver xs ys)

/-- The boundary of a block entry. -/
def matBoundary (k : ι) : MatLetter (A k) (B k) → P⁺
  | .inv _ _ => 0
  | .left a a' => ∑ b, matGen xs ys k (.inv a b) * matEntry xs ys σ k b a' -
      if a = a' then e⁺ (xs k a) else 0
  | .right b b' => ∑ a, matEntry xs ys σ k b a * matGen xs ys k (.inv a b') -
      if b = b' then e⁺ (ys k b) else 0
  | .top b a => ∑ a', matEntry xs ys σ k b a' * matGen xs ys k (.left a' a) -
      ∑ b', matGen xs ys k (.right b b') * matEntry xs ys σ k b' a

/-- The degrees of the enlarged quiver. -/
def matDegrees : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q⁺ i j → ℤ
  | _, _, Sum.inl a => D.degree a
  | _, _, Sum.inr β => matDegree β.l

/-- The boundaries of the enlarged quiver. -/
def matBoundaries : ∀ {i j : Fin n}, @Quiver.Hom (Fin n) Q⁺ i j → P⁺
  | _, _, Sum.inl a => matInclAlg R xs ys (D.boundary a)
  | _, _, Sum.inr β => matBoundary xs ys σ β.k β.l

section units

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem matGen_l (k : ι) (l : MatLetter (A k) (B k)) :
    e⁺ (matTgt xs ys k l) * matGen xs ys k l = matGen xs ys k l :=
  @vertexIdempotent_mul_ofArrow_self R (Fin n) _ (matQuiver xs ys) _ _ _

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem matGen_r (k : ι) (l : MatLetter (A k) (B k)) :
    matGen xs ys k l * e⁺ (matSrc xs ys k l) = matGen xs ys k l :=
  @ofArrow_mul_vertexIdempotent_self R (Fin n) _ (matQuiver xs ys) _ _ _

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
include hl in
theorem matEntry_l (k : ι) (b : B k) (a : A k) :
    e⁺ (ys k b) * matEntry xs ys σ k b a = matEntry xs ys σ k b a := by
  rw [← matInclAlg_vertexIdempotent, ← map_mul, hl]

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
include hr in
theorem matEntry_r (k : ι) (b : B k) (a : A k) :
    matEntry xs ys σ k b a * e⁺ (xs k a) = matEntry xs ys σ k b a := by
  rw [← matInclAlg_vertexIdempotent, ← map_mul, hr]

end units

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem e_mul_ite {v w : Fin n} {p : Prop} [Decidable p] (h : p → v = w) :
    e⁺ v * (if p then e⁺ w else 0) = if p then e⁺ w else 0 := by
  split_ifs with hp
  · rw [h hp, @vertexIdempotent_mul_self R (Fin n) _ (matQuiver xs ys)]
  · rw [mul_zero]

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem ite_mul_e {v w : Fin n} {p : Prop} [Decidable p] (h : p → v = w) :
    (if p then e⁺ w else 0) * e⁺ v = if p then e⁺ w else 0 := by
  split_ifs with hp
  · rw [h hp, @vertexIdempotent_mul_self R (Fin n) _ (matQuiver xs ys)]
  · rw [zero_mul]

include hl in
theorem matBoundary_left (k : ι) (l : MatLetter (A k) (B k)) :
    e⁺ (matTgt xs ys k l) * matBoundary xs ys σ k l = matBoundary xs ys σ k l := by
  cases l with
  | inv a b => simp only [matBoundary, mul_zero]
  | left a a' =>
    simp only [matBoundary, matTgt, mul_sub, Finset.mul_sum, ← mul_assoc]
    rw [e_mul_ite xs ys (fun h ↦ by rw [h])]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [show xs k a = matTgt xs ys k (.inv a b) from rfl, matGen_l]
  | right b b' =>
    simp only [matBoundary, matTgt, mul_sub, Finset.mul_sum, ← mul_assoc]
    rw [e_mul_ite xs ys (fun h ↦ by rw [h])]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [matEntry_l xs ys σ hl]
  | top b a =>
    simp only [matBoundary, matTgt, mul_sub, Finset.mul_sum, ← mul_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [matEntry_l xs ys σ hl]
    · refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [show ys k b = matTgt xs ys k (.right b b') from rfl, matGen_l]

include hr in
theorem matBoundary_right (k : ι) (l : MatLetter (A k) (B k)) :
    matBoundary xs ys σ k l * e⁺ (matSrc xs ys k l) = matBoundary xs ys σ k l := by
  cases l with
  | inv a b => simp only [matBoundary, zero_mul]
  | left a a' =>
    simp only [matBoundary, matSrc, sub_mul, Finset.sum_mul, mul_assoc]
    rw [ite_mul_e xs ys (fun h ↦ by rw [h])]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [matEntry_r xs ys σ hr]
  | right b b' =>
    simp only [matBoundary, matSrc, sub_mul, Finset.sum_mul, mul_assoc]
    rw [ite_mul_e xs ys (fun h ↦ by rw [h])]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [show ys k b' = matSrc xs ys k (.inv a b') from rfl, matGen_r]
  | top b a =>
    simp only [matBoundary, matSrc, sub_mul, Finset.sum_mul, mul_assoc]
    congr 1
    · refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [show xs k a = matSrc xs ys k (.left a' a) from rfl, matGen_r]
    · refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [matEntry_r xs ys σ hr]

include hl in
theorem matBoundaries_left {i j : Fin n} (a : @Quiver.Hom (Fin n) Q⁺ i j) :
    e⁺ j * matBoundaries xs ys D σ a = matBoundaries xs ys D σ a := by
  rcases a with a | ⟨k, l, rfl, rfl⟩
  · change e⁺ j * matInclAlg R xs ys (D.boundary a) = matInclAlg R xs ys (D.boundary a)
    rw [← matInclAlg_vertexIdempotent, ← map_mul, D.boundary_left]
  · exact matBoundary_left xs ys σ hl k l

include hr in
theorem matBoundaries_right {i j : Fin n} (a : @Quiver.Hom (Fin n) Q⁺ i j) :
    matBoundaries xs ys D σ a * e⁺ i = matBoundaries xs ys D σ a := by
  rcases a with a | ⟨k, l, rfl, rfl⟩
  · change matInclAlg R xs ys (D.boundary a) * e⁺ i = matInclAlg R xs ys (D.boundary a)
    rw [← matInclAlg_vertexIdempotent, ← map_mul, D.boundary_right]
  · exact matBoundary_right xs ys σ hr k l

variable (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
  (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)

local notation "G⁺" => @gradeBy R _ (Fin n) (matQuiver xs ys) ℤ _ (matDegrees xs ys D)

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
include hdeg in
theorem matEntry_mem (k : ι) (b : B k) (a : A k) : matEntry xs ys σ k b a ∈ G⁺ 0 :=
  map_mem_gradeBy R Q (matQuiver xs ys) D.degree (matDegrees xs ys D)
    (fun a ↦ Sum.inl a) (fun _ ↦ rfl) (matInclAlg R xs ys)
    (matInclAlg_vertexIdempotent xs ys) (matInclAlg_ofArrow xs ys) (hdeg k b a)

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem matGen_mem (k : ι) (l : MatLetter (A k) (B k)) : matGen xs ys k l ∈ G⁺ (matDegree l) :=
  @ofArrow_mem_gradeBy R _ (Fin n) (matQuiver xs ys) ℤ _ (matDegrees xs ys D) _ _
    (matArrow xs ys k l)

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem matVertex_mem (v : Fin n) : e⁺ v ∈ G⁺ 0 :=
  @vertexIdempotent_mem_gradeBy_zero R _ (Fin n) (matQuiver xs ys) ℤ _ (matDegrees xs ys D) v

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem matMul_mem {x y : P⁺} {a b c : ℤ} (hx : x ∈ G⁺ a) (hy : y ∈ G⁺ b) (h : a + b = c) :
    x * y ∈ G⁺ c := by
  subst h
  apply @gradeBy_mul_gradeBy_le R (Fin n) _ (matQuiver xs ys) ℤ _ (matDegrees xs ys D) _ a b
  exact Submodule.mul_mem_mul hx hy

omit [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] in
theorem matIte_mem {p : Prop} [Decidable p] (v : Fin n) : (if p then e⁺ v else 0) ∈ G⁺ 0 := by
  split_ifs
  · exact matVertex_mem xs ys D v
  · exact Submodule.zero_mem _

include hdeg in
theorem matBoundary_mem (k : ι) (l : MatLetter (A k) (B k)) :
    matBoundary xs ys σ k l ∈ G⁺ (matDegree l + 1) := by
  have ha := matEntry_mem xs ys D σ hdeg k
  have hg := matGen_mem xs ys D k
  cases l with
  | inv a b => exact Submodule.zero_mem _
  | left a a' =>
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun b _ ↦
      matMul_mem xs ys D (hg (.inv a b)) (ha b a') rfl) (matIte_mem xs ys D _)
  | right b b' =>
    exact Submodule.sub_mem _ (Submodule.sum_mem _ fun a _ ↦
      matMul_mem xs ys D (ha b a) (hg (.inv a b')) rfl) (matIte_mem xs ys D _)
  | top b a =>
    exact Submodule.sub_mem _
      (Submodule.sum_mem _ fun a' _ ↦ matMul_mem xs ys D (ha b a') (hg (.left a' a)) rfl)
      (Submodule.sum_mem _ fun b' _ ↦ matMul_mem xs ys D (hg (.right b b')) (ha b' a) rfl)

include hdeg in
theorem matBoundaries_mem {i j : Fin n} (a : @Quiver.Hom (Fin n) Q⁺ i j) :
    matBoundaries xs ys D σ a ∈ G⁺ (matDegrees xs ys D a + 1) := by
  rcases a with a | ⟨k, l, rfl, rfl⟩
  · exact map_mem_gradeBy R Q (matQuiver xs ys) D.degree (matDegrees xs ys D)
      (fun a ↦ Sum.inl a) (fun _ ↦ rfl) (matInclAlg R xs ys)
      (matInclAlg_vertexIdempotent xs ys) (matInclAlg_ofArrow xs ys) (D.boundary_degree a)
  · exact matBoundary_mem xs ys D σ hdeg k l

/-- The differential of the enlarged algebra. -/
abbrev matD : P⁺ →ₗ[R] P⁺ :=
  @liftDerivation R _ (Fin n) (matQuiver xs ys) (matDegrees xs ys D) (matBoundaries xs ys D σ)

include hl hr in
theorem matD_incl (x : P) :
    matD xs ys D σ (matInclAlg R xs ys x) =
      matInclAlg R xs ys (liftDerivation R D.degree D.boundary x) :=
  liftDerivation_map R Q (matQuiver xs ys) D.degree (matDegrees xs ys D) D.boundary
    (matBoundaries xs ys D σ) D.boundary_left D.boundary_right
    (matBoundaries_left xs ys D σ hl) (matBoundaries_right xs ys D σ hr) (fun a ↦ Sum.inl a)
    (fun _ ↦ rfl) (matInclAlg R xs ys) (matInclAlg_vertexIdempotent xs ys)
    (matInclAlg_ofArrow xs ys) (fun _ ↦ rfl) x

include hr in
theorem matD_gen (k : ι) (l : MatLetter (A k) (B k)) :
    matD xs ys D σ (matGen xs ys k l) = matBoundary xs ys σ k l :=
  @liftDerivation_ofArrow R _ (Fin n) (matQuiver xs ys) _ (matDegrees xs ys D)
    (matBoundaries xs ys D σ) (matBoundaries_right xs ys D σ hr) _ _ (matArrow xs ys k l)

include hclosed hl hr in
theorem matD_entry (k : ι) (b : B k) (a : A k) : matD xs ys D σ (matEntry xs ys σ k b a) = 0 := by
  rw [matD_incl xs ys D σ hl hr, hclosed, map_zero]

theorem matD_vertex (v : Fin n) : matD xs ys D σ (e⁺ v) = 0 :=
  @liftDerivation_vertexIdempotent R _ (Fin n) (matQuiver xs ys) _ (matDegrees xs ys D)
    (matBoundaries xs ys D σ) v

theorem matD_ite {p : Prop} [Decidable p] (v : Fin n) :
    matD xs ys D σ (if p then e⁺ v else 0) = 0 := by
  split_ifs
  · exact matD_vertex xs ys D σ v
  · exact map_zero _

include hl hr in
theorem matD_mul {m : ℤ} {x : P⁺} (hx : x ∈ G⁺ m) (y : P⁺) :
    matD xs ys D σ (x * y) =
      matD xs ys D σ x * y + m.negOnePow • (x * matD xs ys D σ y) :=
  @liftDerivation_mul R _ (Fin n) (matQuiver xs ys) _ (matDegrees xs ys D)
    (matBoundaries xs ys D σ) (matBoundaries_left xs ys D σ hl)
    (matBoundaries_right xs ys D σ hr) m x hx y

include hdeg hclosed hl hr in
theorem matD_matBoundary (k : ι) (l : MatLetter (A k) (B k)) :
    matD xs ys D σ (matBoundary xs ys σ k l) = 0 := by
  have ha := matEntry_mem xs ys D σ hdeg k
  have hg := matGen_mem xs ys D k
  have hda := matD_entry xs ys D σ hl hr hclosed k
  have hdg := matD_gen xs ys D σ hr k
  cases l with
  | inv a b => exact map_zero _
  | left a a' =>
    simp only [matBoundary, map_sub, map_sum, matD_ite, sub_zero]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [matD_mul xs ys D σ hl hr (hg _), hdg, hda]
    simp [matBoundary]
  | right b b' =>
    simp only [matBoundary, map_sub, map_sum, matD_ite, sub_zero]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [matD_mul xs ys D σ hl hr (ha _ _), hdg, hda]
    simp [matBoundary]
  | top b a =>
    simp only [matBoundary, map_sub, map_sum]
    have e1 : ∀ a', matD xs ys D σ (matEntry xs ys σ k b a' * matGen xs ys k (.left a' a)) =
        matEntry xs ys σ k b a' * (∑ b'', matGen xs ys k (.inv a' b'') *
          matEntry xs ys σ k b'' a - if a' = a then e⁺ (xs k a') else 0) := by
      intro a'
      rw [matD_mul xs ys D σ hl hr (ha _ _), hda, hdg, zero_mul, zero_add, Int.negOnePow_zero,
        one_smul]
      rfl
    have e2 : ∀ b', matD xs ys D σ (matGen xs ys k (.right b b') * matEntry xs ys σ k b' a) =
        (∑ a'', matEntry xs ys σ k b a'' * matGen xs ys k (.inv a'' b') -
          if b = b' then e⁺ (ys k b) else 0) * matEntry xs ys σ k b' a := by
      intro b'
      rw [matD_mul xs ys D σ hl hr (hg _), hda, hdg, mul_zero, smul_zero, add_zero]
      rfl
    simp only [e1, e2, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
    have h1 : ∑ x, matEntry xs ys σ k b x * (if x = a then e⁺ (xs k x) else 0) =
        matEntry xs ys σ k b a := by
      rw [Finset.sum_eq_single a (fun x _ hx ↦ by rw [ite_eq_right hx, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ a) h), ite_eq_left rfl, matEntry_r xs ys σ hr]
    have h2 : ∑ x, (if b = x then e⁺ (ys k b) else 0) * matEntry xs ys σ k x a =
        matEntry xs ys σ k b a := by
      rw [Finset.sum_eq_single b (fun x _ hx ↦ by rw [ite_eq_right (Ne.symm hx), zero_mul])
        (fun h ↦ absurd (Finset.mem_univ b) h), ite_eq_left rfl, matEntry_l xs ys σ hl]
    rw [h1, h2, Finset.sum_comm]
    simp only [mul_assoc]
    abel

include hdeg hclosed hl hr in
theorem matBoundaries_closed {i j : Fin n} (a : @Quiver.Hom (Fin n) Q⁺ i j) :
    matD xs ys D σ (matBoundaries xs ys D σ a) = 0 := by
  rcases a with a | ⟨k, l, rfl, rfl⟩
  · change matD xs ys D σ (matInclAlg R xs ys (D.boundary a)) = 0
    rw [matD_incl xs ys D σ hl hr, D.boundary_closed, map_zero]
  · exact matD_matBoundary xs ys D σ hl hr hdeg hclosed k l

/-- The quiver DG presentation with the matrix inverse blocks adjoined. -/
def matData : @QuiverDGData R _ n (matQuiver xs ys) :=
  @QuiverDGData.mk R _ n (matQuiver xs ys) (matDegrees xs ys D)
    (matBoundaries xs ys D σ) (matBoundaries_left xs ys D σ hl)
    (matBoundaries_right xs ys D σ hr) (matBoundaries_mem xs ys D σ hdeg)
    (matBoundaries_closed xs ys D σ hl hr hdeg hclosed)

/-- The algebra with the matrix inverse blocks adjoined. -/
abbrev matAlgebra : DifferentialGradedAlgebra R :=
  @QuiverDGData.algebra R _ n (matQuiver xs ys) (matData xs ys D σ hl hr hdeg hclosed)

/-- The map from the old algebra to the algebra with the matrix inverse blocks adjoined. -/
def matHom : D.algebra.Hom (matAlgebra xs ys D σ hl hr hdeg hclosed) where
  toAlgebraHom := matInclAlg R xs ys
  map_grading _ _ ha := map_mem_gradeBy R Q (matQuiver xs ys) D.degree
    (matDegrees xs ys D) (fun a ↦ Sum.inl a) (fun _ ↦ rfl) (matInclAlg R xs ys)
    (matInclAlg_vertexIdempotent xs ys) (matInclAlg_ofArrow xs ys) ha
  map_d x := (matD_incl xs ys D σ hl hr x).symm

end IntegralARC.Kernel
