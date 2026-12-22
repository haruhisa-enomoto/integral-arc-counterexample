module

public import IntegralARC.Kernel.ChartLift

/-! # Comparing the lists at two vertices

An output list can be a known list, a sum, or the complement of a
known summand in a known list. In the last case both known lists
already have compact lifts.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule WindowLift

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

variable {P Q V U L : Type}

abbrev fiberList (u : P → U) (l : P → L) (i : U) := fun p : {p // u p = i} ↦ l p.val

inductive BlockList (u : P → U) (l : P → L) {J : Type} (r : J → L) : Prop
  | one (i : U) (e : J ≃ {p // u p = i}) (he : ∀ j, l (e j).val = r j)
  | add (i i' : U) (e : ({p // u p = i} ⊕ {p // u p = i'}) ≃ J)
      (he : ∀ j, r (e j) = Sum.elim (fiberList u l i) (fiberList u l i') j)
  | cancel (i i' : U) (e : (J ⊕ {p // u p = i'}) ≃ {p // u p = i})
      (he : ∀ j, l (e j).val = Sum.elim r (fiberList u l i') j)

def BlockLists (u : P → U) (l : P → L) (v : Q → V) (r : Q → L) : Prop :=
  ∀ j, BlockList u l (fiberList v r j)

variable {u : P → U} {l : P → L} {v : Q → V} {r : Q → L}

theorem BlockLists.map {L' : Type} (g : L → L') (h : BlockLists u l v r) :
    BlockLists u (g ∘ l) v (g ∘ r) := by
  intro j
  cases h j with
  | one i e he => exact .one i e fun t ↦ congrArg g (he t)
  | add i i' e he =>
    exact .add i i' e (by rintro (t|t) <;> exact congrArg g (he _))
  | cancel i i' e he =>
    exact .cancel i i' e (by rintro (t|t) <;> exact congrArg g (he _))

theorem BlockList.lift {k : Type} [CommRing k] {A : DifferentialGradedAlgebra.{0,0} k}
    {ι : Type} (T : ι → derivedCategory' A) [∀ i, IsCompactObject.{0} (T i)]
    {W : Type} [AddCommGroup W] [Module k W] {S : RowSpec A W L}
    {X : U → DifferentialGradedModule.{0,0,0} A} {Y : DifferentialGradedModule.{0,0,0} A}
    (C : ∀ i, Chart S (X i) (fiberList u l i)) (D : Chart S Y r)
    (h : BlockList u l r) (hx : ∀ i, Lifts T (X i)) : Lifts T Y := by
  cases h with
  | one i e he => exact ((C i).reindex e he).lifts T D (hx i)
  | add i i' e he => exact ((C i).split (C i') (D.reindex e he) T (hx i')).mp (hx i)
  | cancel i i' e he => exact (D.split (C i') ((C i).reindex e he) T (hx i')).mpr (hx i)

end IntegralARC.Kernel
