module

public import IntegralARC.Kernel.InverseBlocks

/-! # Paths of a sum quiver, split at their first new letter

Let a quiver have arrows `H₀ i j ⊕ H₁ i j`: old arrows and new letters. Every path either uses
only old arrows, or factors uniquely as an old path, then a new letter, then an arbitrary path.
In the later-factor-first convention of the path algebra this reads `p = post * g * pre`.
The block quiver of `Kernel/InverseBlocks.lean` is such a sum quiver.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift

section SumQuiver

variable {V : Type} (H₀ H₁ : V → V → Type)

/-- The quiver whose arrows are old arrows or new letters. -/
@[instance_reducible] def sumQuiver : Quiver.{0} V := ⟨fun i j ↦ H₀ i j ⊕ H₁ i j⟩

/-- The quiver of old arrows. -/
@[instance_reducible] def oldQuiver : Quiver.{0} V := ⟨H₀⟩

variable [Quiver.{0} V] {H₀ H₁} (cls : ∀ {i j : V}, (i ⟶ j) ≃ (H₀ i j ⊕ H₁ i j))

/-- A path of the sum quiver from `a` to `b` whose first new letter has been found. -/
structure FirstNew (a b : V) where
  /-- Source of the first new letter. -/
  c : V
  /-- Target of the first new letter. -/
  d : V
  /-- The old path before the first new letter. -/
  pre : @Quiver.Path V (oldQuiver H₀) a c
  /-- The first new letter. -/
  g : H₁ c d
  /-- The rest of the path. -/
  post : Quiver.Path d b

/-- Split a path at its first new letter, for a quiver whose arrows are classified as old
arrows or new letters by `cls`. -/
def splitPath : {a b : V} → Quiver.Path a b →
    @Quiver.Path V (oldQuiver H₀) a b ⊕ FirstNew (H₀ := H₀) (H₁ := H₁) a b
  | _, _, .nil => .inl (@Quiver.Path.nil V (oldQuiver H₀) _)
  | _, _, .cons p e =>
    match splitPath p, cls e with
    | .inl q, .inl e' => .inl (@Quiver.Path.cons V (oldQuiver H₀) _ _ _ q e')
    | .inl q, .inr β => .inr ⟨_, _, q, β, .nil⟩
    | .inr fb, _ => .inr ⟨fb.c, fb.d, fb.pre, fb.g, fb.post.cons e⟩

/-- The number of new letters of a path. -/
def newCount : {a b : V} → Quiver.Path a b → ℕ
  | _, _, .nil => 0
  | _, _, .cons p e => (cls e).elim (fun _ ↦ newCount p) (fun _ ↦ newCount p + 1)

omit [Quiver.{0} V] in
/-- Induction on paths of old arrows. -/
@[elab_as_elim]
theorem oldPath_rec {a : V} {motive : (b : V) → @Quiver.Path V (oldQuiver H₀) a b → Prop}
    (nil : motive a (@Quiver.Path.nil V (oldQuiver H₀) a))
    (cons : ∀ {b c : V} (p : @Quiver.Path V (oldQuiver H₀) a b) (e : H₀ b c),
      motive b p → motive c (@Quiver.Path.cons V (oldQuiver H₀) a b c p e))
    {b : V} (t : @Quiver.Path V (oldQuiver H₀) a b) : motive b t :=
  @Quiver.Path.rec V (oldQuiver H₀) a motive nil (fun p e h ↦ cons p e h) b t

/-- A path of old arrows as a path. -/
def liftOld : {a b : V} → @Quiver.Path V (oldQuiver H₀) a b → Quiver.Path a b :=
  fun {a} {_} q ↦ @Quiver.Path.rec V (oldQuiver H₀) a (fun b _ ↦ Quiver.Path a b) .nil
    (fun _ e p ↦ p.cons (cls.symm (.inl e))) _ q

@[simp] theorem liftOld_nil (a : V) :
    liftOld cls (@Quiver.Path.nil V (oldQuiver H₀) a) = .nil := rfl

@[simp] theorem liftOld_cons {a b c : V} (q : @Quiver.Path V (oldQuiver H₀) a b) (e : H₀ b c) :
    liftOld cls (@Quiver.Path.cons V (oldQuiver H₀) a b c q e) =
      (liftOld cls q).cons (cls.symm (.inl e)) := rfl

/-- A new letter as an arrow. -/
def newArrow {c d : V} (g : H₁ c d) : c ⟶ d := cls.symm (.inr g)

/-- Reassemble a split path. -/
def assemble {a b : V} : @Quiver.Path V (oldQuiver H₀) a b ⊕ FirstNew (H₀ := H₀) (H₁ := H₁) a b →
    Quiver.Path a b
  | .inl q => liftOld cls q
  | .inr fb => (liftOld cls fb.pre).comp ((newArrow cls fb.g).toPath.comp fb.post)

theorem splitPath_liftOld {a b : V} (q : @Quiver.Path V (oldQuiver H₀) a b) :
    splitPath cls (liftOld cls q) = .inl q := by
  induction q using oldPath_rec with
  | nil => simp only [liftOld_nil, splitPath]
  | cons q e ih =>
    rw [liftOld_cons]
    simp only [splitPath, ih, Equiv.apply_symm_apply]

theorem splitPath_assemble_inr {a c d b : V} (pre : @Quiver.Path V (oldQuiver H₀) a c)
    (g : H₁ c d) (post : Quiver.Path d b) :
    splitPath cls ((liftOld cls pre).comp ((newArrow cls g).toPath.comp post)) =
      .inr ⟨c, d, pre, g, post⟩ := by
  induction post with
  | nil =>
    rw [Quiver.Path.comp_nil, Quiver.Path.comp_toPath_eq_cons]
    simp only [splitPath, splitPath_liftOld, newArrow, Equiv.apply_symm_apply]
  | cons post e ih =>
    rw [Quiver.Path.comp_cons, Quiver.Path.comp_cons]
    simp only [splitPath, ih]

theorem splitPath_assemble {a b : V}
    (x : @Quiver.Path V (oldQuiver H₀) a b ⊕ FirstNew (H₀ := H₀) (H₁ := H₁) a b) :
    splitPath cls (assemble cls x) = x := by
  rcases x with q | ⟨c, d, pre, g, post⟩
  · exact splitPath_liftOld cls q
  · exact splitPath_assemble_inr cls pre g post

theorem assemble_splitPath {a b : V} (p : Quiver.Path a b) :
    assemble cls (splitPath cls p) = p := by
  induction p with
  | nil => simp only [splitPath, assemble, liftOld_nil]
  | @cons b' b'' p e ih =>
    obtain ⟨e', rfl⟩ : ∃ e', e = cls.symm e' := ⟨cls e, (Equiv.symm_apply_apply _ _).symm⟩
    rcases h : splitPath cls p with q | fb
    · rw [h] at ih
      rcases e' with a | g
      · have : splitPath cls (p.cons (cls.symm (.inl a))) = .inl
            (@Quiver.Path.cons V (oldQuiver H₀) _ _ _ q a) := by
          simp only [splitPath, h, Equiv.apply_symm_apply]
        rw [this, assemble, liftOld_cons, ← ih]
        rfl
      · have : splitPath cls (p.cons (cls.symm (.inr g))) =
            .inr ⟨_, _, q, g, Quiver.Path.nil⟩ := by
          simp only [splitPath, h, Equiv.apply_symm_apply]
        rw [this, assemble, Quiver.Path.comp_nil, Quiver.Path.comp_toPath_eq_cons, ← ih]
        rfl
    · rw [h] at ih
      have : splitPath cls (p.cons (cls.symm e')) =
          .inr ⟨fb.c, fb.d, fb.pre, fb.g, fb.post.cons (cls.symm e')⟩ := by
        simp only [splitPath, h]
      rw [this, assemble, Quiver.Path.comp_cons, Quiver.Path.comp_cons, ← ih]
      rfl

@[simp] theorem newCount_nil (a : V) : newCount cls (Quiver.Path.nil : Quiver.Path a a) = 0 := by
  simp only [newCount]

theorem newCount_cons_old {a b c : V} (p : Quiver.Path a b) (e : H₀ b c) :
    newCount cls (p.cons (cls.symm (.inl e))) = newCount cls p := by
  simp only [newCount, Equiv.apply_symm_apply, Sum.elim_inl]

theorem newCount_cons_new {a b c : V} (p : Quiver.Path a b) (g : H₁ b c) :
    newCount cls (p.cons (newArrow cls g)) = newCount cls p + 1 := by
  simp only [newCount, newArrow, Equiv.apply_symm_apply, Sum.elim_inr]

theorem newCount_comp {a b c : V} (p : Quiver.Path a b) (q : Quiver.Path b c) :
    newCount cls (p.comp q) = newCount cls p + newCount cls q := by
  induction q with
  | nil => simp only [Quiver.Path.comp_nil, newCount_nil, add_zero]
  | cons q e ih =>
    obtain ⟨e', rfl⟩ : ∃ e', e = cls.symm e' := ⟨cls e, (Equiv.symm_apply_apply _ _).symm⟩
    rw [Quiver.Path.comp_cons]
    rcases e' with a | g
    · rw [newCount_cons_old, newCount_cons_old, ih]
    · rw [show cls.symm (.inr g) = newArrow cls g from rfl,
        newCount_cons_new, newCount_cons_new, ih, add_assoc]

theorem newCount_liftOld {a b : V} (q : @Quiver.Path V (oldQuiver H₀) a b) :
    newCount cls (liftOld cls q) = 0 := by
  induction q using oldPath_rec with
  | nil => simp only [liftOld_nil, newCount_nil]
  | cons q e ih => rw [liftOld_cons, newCount_cons_old, ih]

theorem newCount_assemble_inr {a b : V} (fb : FirstNew (H₀ := H₀) (H₁ := H₁) a b) :
    newCount cls (assemble cls (.inr fb)) = newCount cls fb.post + 1 := by
  simp only [assemble, newCount_comp, newCount_liftOld, zero_add]
  rw [show (newArrow cls fb.g).toPath = Quiver.Path.nil.cons (newArrow cls fb.g) from rfl,
    newCount_cons_new, newCount_nil]
  omega

omit [Quiver.{0} V] in
/-- Composition of old paths. -/
theorem oldComp_cons {a b c d : V} (p : @Quiver.Path V (oldQuiver H₀) a b)
    (q : @Quiver.Path V (oldQuiver H₀) b c) (e : H₀ c d) :
    @Quiver.Path.comp V (oldQuiver H₀) _ _ _ p (@Quiver.Path.cons V (oldQuiver H₀) _ _ _ q e) =
      @Quiver.Path.cons V (oldQuiver H₀) _ _ _ (@Quiver.Path.comp V (oldQuiver H₀) _ _ _ p q) e :=
  rfl

theorem liftOld_comp {a b c : V} (p : @Quiver.Path V (oldQuiver H₀) a b)
    (q : @Quiver.Path V (oldQuiver H₀) b c) :
    liftOld cls (@Quiver.Path.comp V (oldQuiver H₀) _ _ _ p q) =
      (liftOld cls p).comp (liftOld cls q) := by
  induction q using oldPath_rec with
  | nil => rfl
  | cons q e ih => rw [oldComp_cons, liftOld_cons, liftOld_cons, ih, Quiver.Path.comp_cons]

theorem newCount_pos_of_splitPath_inr {a b : V} {p : Quiver.Path a b}
    {fb : FirstNew (H₀ := H₀) (H₁ := H₁) a b} (h : splitPath cls p = .inr fb) :
    newCount cls p = newCount cls fb.post + 1 := by
  rw [← assemble_splitPath cls p, h, newCount_assemble_inr]

theorem newCount_post_lt {a b : V} {p : Quiver.Path a b}
    {fb : FirstNew (H₀ := H₀) (H₁ := H₁) a b} (h : splitPath cls p = .inr fb) :
    newCount cls fb.post < newCount cls p := by
  rw [newCount_pos_of_splitPath_inr cls h]; omega

theorem exists_liftOld_of_newCount_eq_zero {a b : V} {p : Quiver.Path a b}
    (h : newCount cls p = 0) : ∃ q, p = liftOld cls q ∧ splitPath cls p = .inl q := by
  rcases hs : splitPath cls p with q | fb
  · exact ⟨q, by rw [← assemble_splitPath cls p, hs]; rfl, rfl⟩
  · rw [newCount_pos_of_splitPath_inr cls hs] at h; omega

theorem splitPath_liftOld_comp_inr {a a' b : V} (q : @Quiver.Path V (oldQuiver H₀) a' a)
    {p : Quiver.Path a b} {fb : FirstNew (H₀ := H₀) (H₁ := H₁) a b}
    (h : splitPath cls p = .inr fb) :
    splitPath cls ((liftOld cls q).comp p) =
      .inr ⟨fb.c, fb.d, @Quiver.Path.comp V (oldQuiver H₀) _ _ _ q fb.pre, fb.g, fb.post⟩ := by
  have hp : p = assemble cls (.inr fb) := by rw [← h, assemble_splitPath]
  rw [hp, assemble, ← Quiver.Path.comp_assoc, ← liftOld_comp, splitPath_assemble_inr]

theorem splitPath_comp_inl {a b c : V} {p : Quiver.Path a b} {q : Quiver.Path b c}
    {p' : @Quiver.Path V (oldQuiver H₀) a b} {q' : @Quiver.Path V (oldQuiver H₀) b c}
    (hp : splitPath cls p = .inl p') (hq : splitPath cls q = .inl q') :
    splitPath cls (p.comp q) = .inl (@Quiver.Path.comp V (oldQuiver H₀) _ _ _ p' q') := by
  have hp' : p = liftOld cls p' := by rw [← assemble_splitPath cls p, hp]; rfl
  have hq' : q = liftOld cls q' := by rw [← assemble_splitPath cls q, hq]; rfl
  rw [hp', hq', ← liftOld_comp, splitPath_liftOld]

end SumQuiver

end IntegralARC.Kernel
