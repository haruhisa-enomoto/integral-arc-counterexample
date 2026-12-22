module

public import IntegralARC.Line.LineAlgModules
public import StacksFrontier.Algebra.DifferentialGraded.Module.Restriction

/-! # Functoriality of the finite-line algebra -/

@[expose] public noncomputable section

namespace IntegralARC.Line.LineAlg

universe u

variable {R : Type u} [CommRing R]
variable {T S : DifferentialGradedAlgebra.{u, u} R} {d : ℕ}
variable [IsSupportedIn T d] [IsSupportedIn S d]

/-- A DG algebra map acts coefficientwise on the finite-line algebras. -/
def map (f : T.Hom S) : LineAlg T d →ₐ[R] LineAlg S d where
  toFun x := ⟨fun i j ↦ ⟨f.toAlgebraHom (x.pVal i j), f.map_grading _ _ (x.pure i j).2⟩,
    fun i j ↦ ⟨f.toAlgebraHom (x.qVal i j), f.map_grading _ _ (x.diff i j).2⟩⟩
  map_zero' := by
    apply ext_val
    · intro i j
      exact map_zero f.toAlgebraHom
    · intro i j
      exact map_zero f.toAlgebraHom
  map_add' x y := by
    apply ext_val
    · intro i j
      exact map_add f.toAlgebraHom _ _
    · intro i j
      exact map_add f.toAlgebraHom _ _
  map_one' := by
    apply ext_val
    · intro i j
      change f.toAlgebraHom ((one : LineAlg T d).pVal i j) = (one : LineAlg S d).pVal i j
      rw [one_pVal, one_pVal]
      split_ifs <;> simp
    · intro i j
      exact map_zero f.toAlgebraHom
  map_mul' x y := by
    apply ext_val
    · intro i j
      change f.toAlgebraHom (mul x y |>.pVal i j) =
        (LineAlg.mul _ _ : LineAlg S d).pVal i j
      rw [mul_pVal, mul_pVal]
      split_ifs <;> simp only [map_add, map_sub, map_sum, map_mul, f.map_d, map_zsmul,
        map_zero]
    · intro i j
      change f.toAlgebraHom (mul x y |>.qVal i j) =
        (LineAlg.mul _ _ : LineAlg S d).qVal i j
      rw [mul_qVal, mul_qVal, map_sub, map_add, map_sum, map_sum, map_sum]
      simp only [map_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      split_ifs <;> simp only [map_mul, f.map_d, map_zsmul, map_zero]
  commutes' r := by
    apply ext_val
    · intro i j
      change f.toAlgebraHom ((r • one : LineAlg T d).pVal i j) = (r • one : LineAlg S d).pVal i j
      rw [smul_pVal, smul_pVal, one_pVal, one_pVal]
      split_ifs <;> simp
    · intro i j
      change f.toAlgebraHom ((r • one : LineAlg T d).qVal i j) = (r • one : LineAlg S d).qVal i j
      simp [one_qVal]

@[simp]
theorem map_pVal (f : T.Hom S) (x : LineAlg T d) (i j : Fin (d + 1)) :
    (map f x).pVal i j = f.toAlgebraHom (x.pVal i j) := rfl

@[simp]
theorem map_qVal (f : T.Hom S) (x : LineAlg T d) (i j : Fin d) :
    (map f x).qVal i j = f.toAlgebraHom (x.qVal i j) := rfl

/-- An algebra equivalence preserving the grading and differential induces an
equivalence of the finite-line algebras. -/
def congr (e : T.A ≃ₐ[R] S.A)
    (hgrading : ∀ n x, e x ∈ S.grading n ↔ x ∈ T.grading n)
    (hd : ∀ x, e (T.d x) = S.d (e x)) :
    LineAlg T d ≃ₐ[R] LineAlg S d := by
  let f : T.Hom S := ⟨e.toAlgHom, fun n x ↦ (hgrading n x).mpr, hd⟩
  let g : S.Hom T :=
    ⟨e.symm.toAlgHom, fun n y hy ↦ (hgrading n (e.symm y)).mp (by simpa using hy),
      fun y ↦ e.injective (by simp [hd])⟩
  apply AlgEquiv.ofAlgHom (map f) (map g)
  · apply AlgHom.ext
    intro x
    apply ext_val
    · intro i j
      change e (e.symm (x.pVal i j)) = x.pVal i j
      exact e.apply_symm_apply _
    · intro i j
      change e (e.symm (x.qVal i j)) = x.qVal i j
      exact e.apply_symm_apply _
  · apply AlgHom.ext
    intro x
    apply ext_val
    · intro i j
      change e.symm (e (x.pVal i j)) = x.pVal i j
      exact e.symm_apply_apply _
    · intro i j
      change e.symm (e (x.qVal i j)) = x.qVal i j
      exact e.symm_apply_apply _

section ModuleComparison

open DifferentialGradedModule

variable {X : DifferentialGradedModule.{u, u, u} T}
variable {Y : DifferentialGradedModule.{u, u, u} S}

/-- Change the carrier of a line module using an additive equivalence of the underlying
DG modules. -/
def ofDGAddEquiv (e : X.M ≃+ Y.M) : OfDG d X ≃+ OfDG d Y where
  toFun m := ⟨e m.val⟩
  invFun m := ⟨e.symm m.val⟩
  left_inv m := OfDG.ext (e.symm_apply_apply m.val)
  right_inv m := OfDG.ext (e.apply_symm_apply m.val)
  map_add' m n := OfDG.ext (e.map_add m.val n.val)

/-- A semilinear equivalence of DG modules induces a semilinear equivalence for the
coefficientwise map of their line algebras. -/
theorem ofDGAddEquiv_map_smul (f : T.Hom S) (e : X.M ≃+ Y.M)
    (hgr : ∀ n x, x ∈ X.grading n → e x ∈ Y.grading n)
    (hs : ∀ (a : T.A) x, e (MulOpposite.op a • x) = MulOpposite.op (f.toAlgebraHom a) • e x)
    (hd : ∀ x, e (X.d x) = Y.d (e x))
    [IsSupportedInMod X d] [IsSupportedInMod Y d]
    (a : LineAlg T d) (m : OfDG d X) :
    ofDGAddEquiv e (a • m) = map f a • ofDGAddEquiv e m := by
  have hproj (j : Fin (d + 1)) (x : X.M) : e (OfDG.proj X j x) = OfDG.proj Y j (e x) := by
    induction x using DirectSum.Decomposition.inductionOn X.grading with
    | zero => simp [OfDG.proj]
    | add x₁ x₂ h₁ h₂ =>
      rw [OfDG.proj_add, map_add, map_add, OfDG.proj_add, h₁, h₂]
    | @homogeneous n x =>
      rw [OfDG.proj_of_mem x.2, OfDG.proj_of_mem (hgr n x.1 x.2)]
      split_ifs <;> simp
  apply OfDG.ext
  change e (OfDG.act a m).val = (OfDG.act (map f a) (ofDGAddEquiv e m)).val
  simp only [OfDG.act, map_add, map_sum, map_pVal, map_qVal, hd, hs, hproj, ofDGAddEquiv,
    AddEquiv.coe_mk]
  rfl

end ModuleComparison

end IntegralARC.Line.LineAlg
