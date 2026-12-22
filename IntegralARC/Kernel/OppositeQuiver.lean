module

public import IntegralARC.Kernel.KoszulOpposite
public import TauCeti.Combinatorics.Quiver.Opposite
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Map

/-! # Reversing the paths of a quiver on `Fin n`

`RevFin n` carries the opposite quiver on the reversed vertices: an arrow `i ⟶ j` is an arrow
`rev j ⟶ rev i` of the original quiver. Path reversal is a bijection of indexed paths
(`revTotal_bijective`) and induces an anti-isomorphism of path algebras (`revLinear_mul`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift MulOpposite

/-- The vertices of the opposite quiver. -/
def RevFin (n : ℕ) : Type := Fin n

variable {n : ℕ} [Q : Quiver.{0} (Fin n)]

/-- The reversal of a vertex of the opposite quiver. -/
def rv (i : RevFin n) : Fin n := Fin.rev (i : Fin n)

/-- The opposite quiver on the reversed vertices. -/
instance revQuiver : Quiver.{0} (RevFin n) := ⟨fun i j ↦ (rv j ⟶ rv i)⟩

theorem rv_injective : Function.Injective (rv (n := n)) := Fin.rev_injective

theorem rv_surjective : Function.Surjective (rv (n := n)) := Fin.rev_surjective

instance : Finite (RevFin n) := inferInstanceAs (Finite (Fin n))

instance : DecidableEq (RevFin n) := inferInstanceAs (DecidableEq (Fin n))

instance : Fintype (RevFin n) := inferInstanceAs (Fintype (Fin n))

/-- An arrow of the opposite quiver as an arrow of the original quiver. -/
abbrev revArrow {i j : RevFin n} (a : i ⟶ j) : rv j ⟶ rv i := a

/-- Relabelling the opposite quiver as the formal opposite. -/
def revRelabel : RevFin n ⥤q (Fin n)ᵒᵖ where
  obj i := Opposite.op (rv i)
  map a := (revArrow a).op

theorem revRelabel_obj_injective : Function.Injective (revRelabel (n := n)).obj :=
  fun _ _ h ↦ rv_injective (Opposite.op_injective h)

theorem revRelabel_mapPath_injective {i j : RevFin n} (p p' : Quiver.Path i j)
    (h : revRelabel.mapPath p = revRelabel.mapPath p') : p = p' := by
  induction p with
  | nil =>
    cases p' with
    | nil => rfl
    | cons q a => exact absurd h (Quiver.Path.nil_ne_cons _ _)
  | cons q a ih =>
    cases p' with
    | nil => exact absurd h.symm (Quiver.Path.nil_ne_cons _ _)
    | cons q' a' =>
      simp only [Prefunctor.mapPath_cons] at h
      obtain rfl := revRelabel_obj_injective (Quiver.Path.obj_eq_of_cons_eq_cons h)
      obtain rfl := ih q' (eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h))
      have ha := eq_of_heq (Quiver.Path.hom_heq_of_cons_eq_cons h)
      obtain rfl : a = a' := Quiver.Hom.op_inj ha
      rfl

/-- Reversal of indexed paths. -/
def revTotal (x : Quiver.TotalPath (RevFin n)) : Quiver.TotalPath (Fin n) :=
  TauCeti.Quiver.oppositePaths (revRelabel.mapTotalPath x)

/-- Reversing a path of the opposite quiver. -/
def revPath {i j : RevFin n} (p : Quiver.Path i j) : Quiver.Path (rv j) (rv i) :=
  (revRelabel.mapPath p).unop

theorem revTotal_mk {i j : RevFin n} (p : Quiver.Path i j) :
    revTotal ⟨i, j, p⟩ = ⟨rv j, rv i, revPath p⟩ := by
  rw [revTotal, TauCeti.Quiver.oppositePaths_apply, Prefunctor.mapTotalPath_mk]
  rfl

theorem revPath_nil (i : RevFin n) : revPath (Quiver.Path.nil : Quiver.Path i i) = .nil :=
  Quiver.Path.eq_nil_of_length_zero _
    ((Quiver.Path.length_unop (revRelabel.mapPath (Quiver.Path.nil : Quiver.Path i i))).trans
      (by rw [Prefunctor.mapPath_nil]; rfl))

theorem revPath_cons {i j k : RevFin n} (p : Quiver.Path i j) (a : j ⟶ k) :
    revPath (p.cons a) = (revArrow a).toPath.comp (revPath p) := by
  rw [revPath, revPath, Prefunctor.mapPath_cons, ← Quiver.Path.comp_toPath_eq_cons,
    Quiver.Path.unop_comp, Quiver.Path.unop_toPath]
  rfl

theorem revPath_comp {i j k : RevFin n} (p : Quiver.Path i j) (q : Quiver.Path j k) :
    revPath (p.comp q) = (revPath q).comp (revPath p) := by
  rw [revPath, revPath, revPath, Prefunctor.mapPath_comp]
  exact Quiver.Path.unop_comp _ _

theorem revPath_toPath {i j : RevFin n} (a : i ⟶ j) : revPath a.toPath = (revArrow a).toPath := by
  rw [Quiver.Hom.toPath, revPath_cons, revPath_nil]
  rfl

theorem addWeight_revPath (deg : ∀ {i j : Fin n}, (i ⟶ j) → ℤ) {i j : RevFin n}
    (p : Quiver.Path i j) :
    (revPath p).addWeight deg = p.addWeight (fun e ↦ deg (revArrow e)) := by
  induction p with
  | nil => rw [revPath_nil, Quiver.Path.addWeight_nil, Quiver.Path.addWeight_nil]
  | cons p a ih =>
    rw [revPath_cons, Quiver.Path.addWeight_comp, Quiver.Path.addWeight_cons, ih, add_comm]
    simp [Quiver.Hom.toPath]

theorem revTotal_injective : Function.Injective (revTotal (n := n)) := by
  intro x y h
  have h' := TauCeti.Quiver.oppositePaths.injective h
  obtain ⟨i, j, p⟩ := x
  obtain ⟨i', j', p'⟩ := y
  simp only [Prefunctor.mapTotalPath_mk, Sigma.mk.injEq] at h'
  obtain ⟨hi, hrest⟩ := h'
  obtain rfl := revRelabel_obj_injective hi
  obtain ⟨hj, hp⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq hrest))
  obtain rfl := revRelabel_obj_injective hj
  obtain rfl := revRelabel_mapPath_injective p p' (eq_of_heq hp)
  rfl

theorem revRelabel_mapTotalPath_surjective :
    Function.Surjective (revRelabel (n := n)).mapTotalPath := by
  rintro ⟨a, b, p⟩
  obtain ⟨i, rfl⟩ : ∃ i : RevFin n, revRelabel.obj i = a :=
    ⟨Fin.rev a.unop, by simp [revRelabel, rv]⟩
  induction p with
  | nil => exact ⟨⟨i, i, .nil⟩, by rw [Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_nil]⟩
  | @cons c b q e ih =>
    obtain ⟨⟨i', j, p'⟩, hx⟩ := ih
    simp only [Prefunctor.mapTotalPath_mk, Sigma.mk.injEq] at hx
    obtain ⟨hi, hrest⟩ := hx
    obtain rfl := revRelabel_obj_injective hi
    obtain ⟨hc, hq⟩ := (Sigma.mk.inj_iff.mp (eq_of_heq hrest))
    subst hc
    obtain rfl := eq_of_heq hq
    obtain ⟨k, rfl⟩ : ∃ k : RevFin n, revRelabel.obj k = b :=
      ⟨Fin.rev b.unop, by simp [revRelabel, rv]⟩
    refine ⟨⟨_, k, p'.cons (show j ⟶ k from e.unop)⟩, ?_⟩
    rw [Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_cons]
    rfl

theorem revTotal_bijective : Function.Bijective (revTotal (n := n)) :=
  ⟨revTotal_injective, TauCeti.Quiver.oppositePaths.surjective.comp revRelabel_mapTotalPath_surjective⟩

/-- Reversal of indexed paths as an equivalence. -/
def revTotalEquiv : Quiver.TotalPath (RevFin n) ≃ Quiver.TotalPath (Fin n) :=
  Equiv.ofBijective _ revTotal_bijective

variable (R : Type) [CommRing R]

/-- Path reversal on path algebras. -/
def revLinear : pathAlgebra R (RevFin n) ≃ₗ[R] pathAlgebra R (Fin n) :=
  (pathAlgebraBasis R (RevFin n)).equiv (pathAlgebraBasis R (Fin n)) revTotalEquiv

variable {R}

theorem revLinear_ofPath (x : Quiver.TotalPath (RevFin n)) :
    revLinear R (ofPath x) = ofPath (revTotal x) := by
  have h := (pathAlgebraBasis R (RevFin n)).equiv_apply x (pathAlgebraBasis R (Fin n))
    revTotalEquiv
  simp only [coe_pathAlgebraBasis, revTotalEquiv, Equiv.ofBijective_apply] at h
  exact h

theorem revLinear_vertexIdempotent (v : RevFin n) :
    revLinear R (vertexIdempotent R v) = vertexIdempotent R (rv v) := by
  rw [vertexIdempotent_eq_ofPath, revLinear_ofPath, revTotal_mk, revPath_nil,
    vertexIdempotent_eq_ofPath]

theorem revLinear_ofArrow {i j : RevFin n} (a : i ⟶ j) :
    revLinear R (ofArrow a) = ofArrow (revArrow a) := by
  rw [ofArrow_eq_ofPath, revLinear_ofPath, revTotal_mk, revPath_toPath, ofArrow_eq_ofPath]

theorem revLinear_ofPath_mul (x y : Quiver.TotalPath (RevFin n)) :
    revLinear R (ofPath x * ofPath y) = revLinear R (ofPath y) * revLinear R (ofPath x) := by
  obtain ⟨a, b, p⟩ := x
  obtain ⟨c, a', q⟩ := y
  rw [revLinear_ofPath, revLinear_ofPath, revTotal_mk, revTotal_mk]
  by_cases h : a' = a
  · subst h
    rw [ofPath_mul_ofPath_of_comp, revLinear_ofPath, revTotal_mk, revPath_comp,
      ofPath_mul_ofPath_of_comp]
  · rw [ofPath_mul_ofPath_of_not_composable h, map_zero,
      ofPath_mul_ofPath_of_not_composable (fun h' ↦ h (rv_injective h').symm)]

theorem revLinear_mul (f g : pathAlgebra R (RevFin n)) :
    revLinear R (f * g) = revLinear R g * revLinear R f := by
  induction f using induction_linear with
  | zero => simp
  | add f f' hf hf' => rw [add_mul, map_add, hf, hf', map_add, mul_add]
  | single x c =>
    induction g using induction_linear with
    | zero => simp
    | add g g' hg hg' => rw [mul_add, map_add, hg, hg', map_add, add_mul]
    | single y d =>
      rw [single_eq_smul_ofPath, single_eq_smul_ofPath, smul_mul_smul_comm, map_smul,
        revLinear_ofPath_mul, map_smul, map_smul, smul_mul_smul_comm, mul_comm d c]

theorem revLinear_mem_gradeBy (deg : ∀ {i j : Fin n}, (i ⟶ j) → ℤ) (m : ℤ)
    (f : pathAlgebra R (RevFin n)) :
    revLinear R f ∈ gradeBy R deg m ↔ f ∈ gradeBy R (fun e ↦ deg (revArrow e)) m := by
  have hmap : (gradeBy R (fun e ↦ deg (revArrow e)) m).map (revLinear R).toLinearMap =
      gradeBy R deg m := by
    rw [gradeBy_eq_span_image_basis, gradeBy_eq_span_image_basis, Submodule.map_span,
      ← Set.image_comp]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply, coe_pathAlgebraBasis,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨⟨i, j, p⟩, hx, rfl⟩
      refine ⟨revTotal ⟨i, j, p⟩, ?_, (revLinear_ofPath _).symm⟩
      rw [revTotal_mk]
      exact (addWeight_revPath deg p).trans hx
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨⟨i, j, p⟩, rfl⟩ := revTotal_bijective.2 y
      refine ⟨⟨i, j, p⟩, ?_, revLinear_ofPath _⟩
      rw [revTotal_mk] at hy
      exact (addWeight_revPath deg p).symm.trans hy
  rw [← hmap, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

end IntegralARC.Kernel
