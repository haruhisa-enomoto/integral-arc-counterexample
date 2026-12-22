/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.UnionLadder

/-! # Letter tables and homomorphisms

A DG homomorphism carries a letter table to a letter table with the same records. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.LetterSys

open TauCeti IntegralARC.WordPoly

variable {k : Type} [CommRing k] {B C : DifferentialGradedAlgebra.{0, 0} k} (f : B.Hom C) {ρ : ℕ → B.A} {n : ℕ}

/-- The images of the letters. -/
def homV (ρ : ℕ → B.A) (a : ℕ) : C.A := f.toAlgebraHom (ρ a)

lemma evalW_hom : ∀ w : Word, evalW (homV f ρ) w = f.toAlgebraHom (evalW ρ w)
  | [] => (map_one _).symm
  | a :: w => by rw [evalW_cons, evalW_cons, map_mul, evalW_hom w]; rfl

lemma eval_hom : ∀ p : Poly, eval (homV f ρ) p = f.toAlgebraHom (eval ρ p)
  | [] => (map_zero _).symm
  | (c, w) :: p => by rw [eval_cons, eval_cons, map_add, map_zsmul, evalW_hom, eval_hom p]

theorem Good.hom {S : LetterSys} (h : S.Good ρ n) : S.Good (homV f ρ) n where
  mem a ha := f.map_grading _ _ (h.mem a ha)
  left a ha := (map_mul f.toAlgebraHom _ _).symm.trans (congrArg _ (h.left a ha))
  right a ha := (map_mul f.toAlgebraHom _ _).symm.trans (congrArg _ (h.right a ha))
  d a ha := (f.map_d _).symm.trans ((congrArg _ (h.d a ha)).trans (eval_hom f _).symm)
  rel a ha b hb q hq := (map_mul f.toAlgebraHom _ _).symm.trans ((congrArg _ (h.rel a ha b hb q hq)).trans
    (eval_hom f _).symm)

lemma ValOK.hom {E : Vals} (h : ValOK ρ n E) : ValOK (homV f ρ) n E := fun a ha q hq ↦
  ⟨(h a ha q hq).1, (congrArg _ (h a ha q hq).2).trans (eval_hom f _).symm⟩

/-- A letter without value can be added. -/
lemma ValOK.snoc {E : Vals} (h : ValOK ρ n E) (hn : (E n).isNone = true) (x : B.A) :
    ValOK (snocV ρ n x) (n + 1) E := fun a ha q hq ↦ by
  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h1 | rfl
  · obtain ⟨h2, h3⟩ := h a h1 q hq
    exact ⟨below_mono (Nat.le_succ _) h2, by rw [snocV_lt h1, h3, eval_congr (fun _ hb ↦ snocV_lt hb) _ h2]⟩
  · rw [hq] at hn; cases hn

end IntegralARC.Kernel.LetterSys
