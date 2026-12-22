module

public import IntegralARC.Kernel.MatrixCone
public import IntegralARC.Kernel.TestCones
public import IntegralARC.Lift.OrderedQuiver

/-! # Local modules are restrictions

Over an ordered quiver presentation with finitely many arrows, a homotopically projective module
`Y` with no derived maps from shifts of the matrix test cones is the restriction of a module over
the algebra with the matrix inverse blocks (`exists_restrict_iso_of_local`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule MulOpposite TauCeti TauCeti.PathAlgebra
  IntegralARC.Lift

variable {R : Type} [CommRing R]

/-- **Derived locality gives homotopy vanishing.** If a homotopically projective `T` has no
derived maps from its shifts to `Y`, then every closed map `T → Y[m]` is null-homotopic. -/
theorem toHomotopyCategory_map_eq_zero_of_local {A : DifferentialGradedAlgebra.{0, 0} R}
    {T Y : DifferentialGradedModule.{0, 0, 0} A}
    (hT : (acyclic' A).leftOrthogonal ((toHomotopyCategory A).obj T))
    (hloc : ∀ (n : ℤ) (f : ((toDerivedCategory' A).obj T)⟦n⟧ ⟶ (toDerivedCategory' A).obj Y),
      f = 0)
    (m : ℤ) (F : T ⟶ Y.shift m) : (toHomotopyCategory A).map F = 0 := by
  let Q := (quasiIsomorphisms' A).Q
  let K := toHomotopyCategory A
  let eShift : (Q.obj (K.obj Y))⟦m⟧ ≅ Q.obj (K.obj (Y.shift m)) :=
    ((Q.commShiftIso m).symm.app (K.obj Y)) ≪≫
      Q.mapIso (eqToIso (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ Y m))
  let φ : Q.obj (K.obj T) ⟶ (Q.obj (K.obj Y))⟦m⟧ := Q.map (K.map F) ≫ eShift.inv
  have hψ := hloc (-m) ((CategoryTheory.shiftFunctor (derivedCategory' A) (-m)).map φ ≫
    (shiftFunctorCompIsoId _ m (-m) (add_neg_cancel m)).hom.app _)
  have hφ' : (CategoryTheory.shiftFunctor (derivedCategory' A) (-m)).map φ = 0 :=
    (cancel_mono ((shiftFunctorCompIsoId _ m (-m) (add_neg_cancel m)).hom.app _)).mp
      (by rw [hψ, Limits.zero_comp])
  have hφ : φ = 0 := (CategoryTheory.shiftFunctor (derivedCategory' A) (-m)).map_injective
    (by rw [hφ', Functor.map_zero])
  have hQ : Q.map (K.map F) = Q.map 0 := by
    rw [Functor.map_zero]
    exact (cancel_mono eShift.inv).mp (by rw [Limits.zero_comp]; exact hφ)
  exact (bijective_q_map_of_leftOrthogonal hT (K.obj (Y.shift m))).1 hQ

variable {n : ℕ} [Quiver.{0} (Fin n)] [∀ i j : Fin n, Finite (i ⟶ j)]
  (D : OrderedQuiverDGData R (n := n))

/-- Paths of an ordered quiver with finitely many arrows have bounded degrees. -/
theorem exists_pathWt_le :
    ∃ top : ℤ, ∀ x : Quiver.TotalPath (Fin n), pathWt D.toQuiverDGData x ≤ top := by
  have : Finite (Quiver.TotalPath (Fin n)) := finite_paths_of_isAcyclic D.acyclic
  obtain ⟨top, htop⟩ := (Set.finite_range (pathWt D.toQuiverDGData)).bddAbove
  exact ⟨top, fun x ↦ htop ⟨x, rfl⟩⟩

/-- **Locality makes the matrix cone acyclic.** -/
theorem matCone_acyclic_of_local {p q : ℕ} (xs : Fin p → Fin n) (ys : Fin q → Fin n)
    (σ : Fin q → Fin p → pathAlgebra R (Fin n))
    (hl : ∀ b a, vertexIdempotent R (ys b) * σ b a = σ b a)
    (hr : ∀ b a, σ b a * vertexIdempotent R (xs a) = σ b a)
    (hdeg : ∀ b a, σ b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ b a, liftDerivation R D.degree D.boundary (σ b a) = 0)
    (Y : DifferentialGradedModule.{0, 0, 0} D.finiteDirectedDGA.toDGA)
    (hloc : ∀ (m : ℤ) (F : testCone (A := D.finiteDirectedDGA) xs ys σ hl hdeg hclosed ⟶
      Y.shift m), (toHomotopyCategory D.finiteDirectedDGA.toDGA).map F = 0) :
    (matCone (D := D.toQuiverDGData) Y xs ys σ hdeg hclosed hr).Acyclic := by
  refine matCone_acyclic Y xs ys σ hdeg hclosed hr (fun m z hz hdz w hw hdw ↦ ?_)
    (fun m z hz hdz ↦ ?_)
  · obtain ⟨v, hv, hve, hdv⟩ := testCone_inj (A := D.finiteDirectedDGA) xs ys σ hl hdeg hclosed
      Y hr hloc m z (fun b ↦ (hz b).1) (fun b ↦ (hz b).2) hdz w (fun a ↦ (hw a).1)
      (fun a ↦ (hw a).2) hdw
    exact ⟨v, fun b ↦ ⟨hv b, hve b⟩, hdv⟩
  · obtain ⟨c, hc, hce, hdc, w, hw, hwe, hzw⟩ := testCone_surj (A := D.finiteDirectedDGA) xs ys σ
      hl hdeg hclosed Y hr hloc m z (fun a ↦ (hz a).1) (fun a ↦ (hz a).2) hdz
    exact ⟨c, fun b ↦ ⟨hc b, hce b⟩, hdc, w, fun a ↦ ⟨hw a, hwe a⟩, hzw⟩

/-- **Local modules are restrictions.** Over an ordered quiver presentation with finitely many
arrows, a homotopically projective module with no derived maps from the shifts of the matrix test
cones is the restriction of a module over the algebra with the matrix inverse blocks. -/
theorem exists_restrict_iso_of_local {ι : Type} {p q : ι → ℕ} (xs : ∀ k, Fin (p k) → Fin n)
    (ys : ∀ k, Fin (q k) → Fin n) (σ : ∀ k, Fin (q k) → Fin (p k) → pathAlgebra R (Fin n))
    (hl : ∀ k b a, vertexIdempotent R (ys k b) * σ k b a = σ k b a)
    (hr : ∀ k b a, σ k b a * vertexIdempotent R (xs k a) = σ k b a)
    (hdeg : ∀ k b a, σ k b a ∈ gradeBy R D.degree 0)
    (hclosed : ∀ k b a, liftDerivation R D.degree D.boundary (σ k b a) = 0)
    (Y : DifferentialGradedModule.{0, 0, 0} D.finiteDirectedDGA.toDGA)
    (hY : (acyclic' D.finiteDirectedDGA.toDGA).leftOrthogonal
      ((toHomotopyCategory D.finiteDirectedDGA.toDGA).obj Y))
    (hloc : ∀ k (m : ℤ) (f : ((toDerivedCategory' D.finiteDirectedDGA.toDGA).obj
        (testCone (A := D.finiteDirectedDGA) (xs k) (ys k) (σ k) (hl k) (hdeg k) (hclosed k)))⟦m⟧ ⟶
        (toDerivedCategory' D.finiteDirectedDGA.toDGA).obj Y), f = 0) :
    ∃ Z : DifferentialGradedModule.{0, 0, 0}
        (matAlgebra xs ys D.toQuiverDGData σ hl hr hdeg hclosed),
      Nonempty (restrictScalars (matHom xs ys D.toQuiverDGData σ hl hr hdeg hclosed) Z ≅ Y) := by
  obtain ⟨top, htop⟩ := exists_pathWt_le D
  refine exists_restrict_iso_of_acyclic (D := D.toQuiverDGData) xs ys σ hl hr hdeg hclosed Y hY
    (fun _ ↦ ⟨top, fun x _ ↦ htop x⟩) fun k ↦ ?_
  refine matCone_acyclic_of_local D (xs k) (ys k) (σ k) (hl k) (hr k) (hdeg k) (hclosed k) Y
    fun m F ↦ ?_
  refine toHomotopyCategory_map_eq_zero_of_local ?_ (hloc k) m F
  exact FiniteDirectedDGA.HasFiniteVertexCell.leftOrthogonal_acyclic _
    (FiniteDirectedDGA.HasFiniteVertexCell.cone _
      (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun _ ↦
        FiniteDirectedDGA.HasFiniteVertexCell.vertexProj _)
      (FiniteDirectedDGA.HasFiniteVertexCell.directSumFin fun _ ↦
        FiniteDirectedDGA.HasFiniteVertexCell.vertexProj _))

end IntegralARC.Kernel
