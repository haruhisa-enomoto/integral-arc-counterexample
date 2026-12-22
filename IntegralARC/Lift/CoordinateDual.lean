module

public import StacksFrontier.Algebra.DifferentialGraded.Module.DegreeZeroAlgebra
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The coordinate dual of a module as a right DG module

Functionals on a module `V` form a right module over `End V` by precomposition.
Placed in degree zero with zero differential this is a right DG module over the
operator algebra viewed as a DG algebra concentrated in degree zero.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

variable (R : Type) [CommRing R] (V : Type) [AddCommGroup V] [Module R V]

/-- Right action on functionals by precomposition with the left action on coordinates. -/
def dualAction :
    (Module.End R V)ᵐᵒᵖ →+* Module.End R (Module.Dual R V) where
  toFun f := f.unop.dualMap
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := by ext f x; simp [LinearMap.dualMap_apply']
  map_add' a b := by ext f x; simp [LinearMap.dualMap_apply']

/-- The dual of the coordinate space as a right DG module over the ordinary operator algebra. -/
def coordinateDual :
    DifferentialGradedModule.{0,0,0} (DifferentialGradedAlgebra.degreeZero R
      (Module.End R V)) := by
  let M := Module.Dual R V
  letI : Module (Module.End R V)ᵐᵒᵖ M := Module.compHom M (dualAction R V)
  letI : IsScalarTower R (Module.End R V)ᵐᵒᵖ M :=
    ⟨fun c f g ↦ LinearMap.ext fun x ↦ by
      change g (c • (f.unop x)) = c • g (f.unop x)
      exact g.map_smul c (f.unop x)⟩
  let G (p : ℤ) : Submodule R M := if p = 0 then ⊤ else ⊥
  have htop (x : M) : x ∈ G 0 := by simp [G]
  let u : M →+ G 0 :=
    { toFun := fun x ↦ ⟨x, htop x⟩
      map_zero' := Subtype.ext rfl
      map_add' _ _ := Subtype.ext rfl }
  let incl := DirectSum.of (fun p : ℤ ↦ ↥(G p)) (0 : ℤ)
  letI : DirectSum.Decomposition G :=
    { decompose' := incl.comp u
      left_inv := by intro x; simp [incl, u]
      right_inv := by
        intro x
        change incl (u (DirectSum.coeAddMonoidHom G x)) = x
        induction x using DirectSum.induction_on with
        | zero => simp
        | of p x =>
          rw [DirectSum.coeAddMonoidHom_of]
          by_cases hp : p = 0
          · subst p; rfl
          · have hx : x = 0 := by apply Subtype.ext; simpa [G, hp] using x.2
            subst x
            simp
        | add x y hx hy => rw [map_add, map_add, map_add, hx, hy] }
  exact
    { M := M
      grading := G
      smul_mem := by
        intro i j x a hx ha
        by_cases hi : i = 0
        · subst i
          by_cases hj : j = 0
          · subst j; exact htop _
          · have hzero : a = 0 := by
              simpa [DifferentialGradedAlgebra.degreeZeroGrading, hj] using ha
            subst a
            rw [MulOpposite.op_zero, zero_smul]
            exact (G _).zero_mem
        · have hzero : x = 0 := by simpa [G, hi] using hx
          subst x
          rw [smul_zero]
          exact (G _).zero_mem
      d := 0
      d_comp_d := rfl
      d_mem := by intro i x hx; exact (G _).zero_mem
      leibniz := by intro i j x a hx ha; simp [DifferentialGradedAlgebra.degreeZero] }

theorem coordinateDual_grading (p : ℤ) :
    (coordinateDual R V).grading p = if p = 0 then ⊤ else ⊥ := rfl

theorem coordinateDual_d : (coordinateDual R V).d = 0 := rfl

end IntegralARC.Lift
