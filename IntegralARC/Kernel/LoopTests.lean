module

public import IntegralARC.Kernel.NonpositiveBlocks
public import IntegralARC.Kernel.MatrixRep

/-! # Inverting a family of closed loops

A representation taking the loops to their vertex idempotents extends
strictly. It sends the new inverses to the same idempotents and all
three families of homotopies to zero.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open TauCeti TauCeti.PathAlgebra IntegralARC.Lift

variable {k : Type} [CommRing k] {n : ℕ} [Q : Quiver.{0} (Fin n)]
  {ι : Type} {D : QuiverDGData k (n := n)}

structure LoopTests (D : QuiverDGData k (n := n)) (ι : Type) where
  v : ι → Fin n
  x : ι → pathAlgebra k (Fin n)
  left : ∀ i, vertexIdempotent k (v i) * x i = x i
  right : ∀ i, x i * vertexIdempotent k (v i) = x i
  gr : ∀ i, x i ∈ gradeBy k D.degree 0
  closed : ∀ i, D.algebra.d (x i) = 0

namespace LoopTests

variable (t : LoopTests D ι)

abbrev vs (i : ι) (_ : Unit) := t.v i
abbrev quiv := matQuiver (A := fun _ ↦ Unit) (B := fun _ ↦ Unit) t.vs t.vs
abbrev coeff (i : ι) (_ _ : Unit) := t.x i

abbrev plus := matData (A := fun _ ↦ Unit) (B := fun _ ↦ Unit) t.vs t.vs D t.coeff
  (fun i _ _ ↦ t.left i) (fun i _ _ ↦ t.right i) (fun i _ _ ↦ t.gr i) (fun i _ _ ↦ t.closed i)

abbrev alg := @QuiverDGData.algebra k _ n t.quiv t.plus
abbrev incl : D.algebra.Hom t.alg := matHom t.vs t.vs D t.coeff
  (fun i _ _ ↦ t.left i) (fun i _ _ ↦ t.right i) (fun i _ _ ↦ t.gr i) (fun i _ _ ↦ t.closed i)

theorem epi (h : NonposLetters D) : IsHomologicalEpi t.incl :=
  epi_mat_nonpos h t.vs t.vs t.coeff (fun i _ _ ↦ t.left i) (fun i _ _ ↦ t.right i)
    (fun i _ _ ↦ t.gr i) (fun i _ _ ↦ t.closed i)

theorem nonpos (h : NonposLetters D) : Line.IsNonpositiveDGA t.alg :=
  nonpos_mat h t.vs t.vs t.coeff (fun i _ _ ↦ t.left i) (fun i _ _ ↦ t.right i)
    (fun i _ _ ↦ t.gr i) (fun i _ _ ↦ t.closed i)

variable {S : Type} [Ring S] [Algebra k S] (E : QuiverEvaluation k n S)

def extra (i : ι) : MatLetter Unit Unit → S
  | .inv _ _ => E.idem (t.v i)
  | _ => 0

def ev : @QuiverEvaluation k _ n t.quiv S _ _ :=
  @QuiverEvaluation.mk k _ n t.quiv S _ _ E.idem E.orthogonal
    (fun {_ _} a ↦ match a with
      | Sum.inl b => E.arrow b
      | Sum.inr b => t.extra E b.k b.l)
    (fun {_ _} g ↦ by
      rcases g with a | ⟨i, l, rfl, rfl⟩
      · exact E.arrow_left a
      · cases l
        · exact E.orthogonal.idem _
        all_goals exact mul_zero _)
    (fun {_ _} g ↦ by
      rcases g with a | ⟨i, l, rfl, rfl⟩
      · exact E.arrow_right a
      · cases l
        · exact E.orthogonal.idem _
        all_goals exact zero_mul _)

abbrev rho : t.alg.A →ₐ[k] S := @QuiverEvaluation.algHom k _ n t.quiv _ _ _ (t.ev E)

theorem rho_incl (x : D.algebra.A) : t.rho E (t.incl.toAlgebraHom x) = E.algHom x := by
  have he : (t.rho E).comp (matInclAlg k t.vs t.vs) = E.algHom := by
    refine algHom_ext_vertexIdempotent_ofArrow k (fun v ↦ ?_) (fun {i j} a ↦ ?_)
    · rw [AlgHom.comp_apply, matInclAlg_vertexIdempotent, E.algHom_idem]
      exact @QuiverEvaluation.algHom_idem k _ n t.quiv _ _ _ (t.ev E) v
    · rw [AlgHom.comp_apply, matInclAlg_ofArrow, E.algHom_arrow]
      exact @QuiverEvaluation.algHom_arrow k _ n t.quiv _ _ _ (t.ev E) i j (.inl a)
  exact DFunLike.congr_fun he x

abbrev gen (i : ι) (l : MatLetter Unit Unit) : t.alg.A := matGen t.vs t.vs i l

theorem rho_gen (i : ι) (l : MatLetter Unit Unit) : t.rho E (t.gen i l) = t.extra E i l :=
  @QuiverEvaluation.algHom_arrow k _ n t.quiv _ _ _ (t.ev E) _ _ (matArrow t.vs t.vs i l)

theorem rho_bd (h : ∀ i, E.algHom (t.x i) = E.idem (t.v i)) (i : ι) (l : MatLetter Unit Unit) :
    t.rho E (matBoundary t.vs t.vs t.coeff i l) = 0 := by
  have hi : t.rho E (matEntry t.vs t.vs t.coeff i () ()) = E.idem (t.v i) :=
    (t.rho_incl E (t.x i)).trans (h i)
  have hv : t.rho E (@vertexIdempotent k (Fin n) _ t.quiv (t.v i)) = E.idem (t.v i) :=
    @QuiverEvaluation.algHom_idem k _ n t.quiv _ _ _ (t.ev E) _
  have hg (l : MatLetter Unit Unit) :
      t.rho E (matGen t.vs t.vs i l) = t.extra E i l := t.rho_gen E i l
  rcases l with ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩ | ⟨⟨⟩, ⟨⟩⟩ <;>
    simp only [matBoundary, Fintype.sum_unique, map_sub, map_zero, map_mul,
      show (default : Unit) = () from rfl, hi, hg, extra, show E.idem (t.v i) * E.idem (t.v i) = E.idem (t.v i) from E.orthogonal.idem _, ite_true, hv, mul_zero, zero_mul, sub_self]

end LoopTests

end IntegralARC.Kernel
