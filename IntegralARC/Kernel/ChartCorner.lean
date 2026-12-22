module

public import IntegralARC.Kernel.ChartSplit
public import IntegralARC.Kernel.HonestBimoduleLift

/-! # Restricting row coordinates to a vertex corner -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel.Chart

open CategoryTheory DifferentialGradedModule MulOpposite

variable {k : Type} [CommRing k] {A B : DifferentialGradedAlgebra.{0,0} k}
  {W : Type} [AddCommGroup W] [Module k W] {L : Type} {S : RowSpec A W L}
  {J : Type} {l : J → L}
  (φ : A.Hom B) (M : DifferentialGradedModule.{0,0,0} B) (E : CornerIdem B)
  (C : Chart S (restrictScalars φ M) l) (P : J → Prop) [DecidablePred P]
  (h : ∀ (x : M.M) (j : J), C.m (E.p M x) j = if P j then C.m x j else 0)

include h in
theorem val_zero (x : (E.corner M).M) (j : J) (hj : ¬P j) : C.m (E.val M x) j = 0 := by
  simpa only [E.p_apply, E.val_mem, ite_eq_right hj] using h (E.val M x) j

include h in
def corner : Chart S (restrictScalars φ (E.corner M)) (fun j : Subtype P ↦ l j.val) where
  m := { toFun := fun x j ↦ C.m (E.val M x) j.val
         map_add' := fun x y ↦ by rw [E.val_add, map_add]; rfl
         map_smul' := fun c x ↦ by
           change (fun j : Subtype P ↦ C.m (c • E.val M x) j.val) = _
           rw [map_smul]; rfl }
  inj := by
    intro x y he
    apply E.val_injective M
    apply C.inj
    funext j
    by_cases hj : P j
    · exact congrFun he ⟨j,hj⟩
    · rw [val_zero φ M E C P h _ _ hj, val_zero φ M E C P h _ _ hj]
  supp x j := C.supp (E.val M x) j.val
  onto f hf := by
    let g (j : J) := if hj : P j then f ⟨j,hj⟩ else 0
    have hs (j : J) : S.supp (l j) (g j) := by
      by_cases hj : P j
      · rw [show g j = _ from dite_eq_left hj]
        exact hf ⟨j,hj⟩
      · rw [show g j = _ from dite_eq_right hj]
        exact S.supp_zero _
    obtain ⟨x,hx⟩ := C.onto _ hs
    refine ⟨E.elt M (E.p M x) (E.p_p M x), funext fun j ↦ ?_⟩
    change C.m (E.p M x) j.val = _
    rw [h, ite_eq_left j.property, hx]
    exact dite_eq_left j.property
  deg n x := by
    refine (E.mem_corner_grading M n x).trans ((C.deg n _).trans ?_)
    constructor
    · exact fun hx j ↦ hx j.val
    · intro hx j
      by_cases hj : P j
      · exact hx ⟨j,hj⟩
      · rw [val_zero φ M E C P h _ _ hj]
        exact C.degree_zero n j
  diff x j := C.diff (E.val M x) j.val
  mul x a j := by
    change C.m (E.p M (op a • (show (restrictScalars φ M).M from E.val M x))) j.val =
      S.act a (C.m (E.val M x) j.val)
    rw [h, ite_eq_left j.property, C.mul]

end IntegralARC.Kernel.Chart
