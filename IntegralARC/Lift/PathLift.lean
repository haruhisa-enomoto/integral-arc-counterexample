module

public import IntegralARC.Lift.OrderedQuiver

/-!
# A sealed algebra map out of a path algebra

`pathLift` is `TauCeti.PathAlgebra.liftAlgHom`, but its body is kept in an `opaque` constant. All uses
in this package need only its values on paths, `pathLift_ofPath`.

The reason is the cost of a full replay of the proofs. A module file does not see the body of
`liftAlgHom`. A checker that replays an export sees all bodies, and then the comparison of two modules
over a path algebra unfolds the sums in this map. One such comparison needed more than 36 GB.
-/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open TauCeti TauCeti.PathAlgebra

variable (k : Type*) {Q B : Type*} [CommSemiring k] [Quiver Q] [Semiring B] [Algebra k B]
  (F : TauCeti.Quiver.TotalPath Q → B)
  (hcomp : ∀ {a b c : Q} (p : _root_.Quiver.Path a b) (q : _root_.Quiver.Path c a),
    F ⟨a, b, p⟩ * F ⟨c, a, q⟩ = F ⟨c, b, q.comp p⟩)
  (hzero : ∀ {x y : TauCeti.Quiver.TotalPath Q}, y.2.1 ≠ x.1 → F x * F y = 0)
  [Finite Q]
  (hone : letI := Fintype.ofFinite Q; ∑ v : Q, F ⟨v, v, _root_.Quiver.Path.nil⟩ = 1)

/-- The algebra map with the given values on paths, together with these values. -/
opaque pathLiftAux : {g : pathAlgebra k Q →ₐ[k] B // ∀ x, g (ofPath x) = F x} :=
  ⟨liftAlgHom k F hcomp hzero hone, liftAlgHom_ofPath k F hcomp hzero hone⟩

/-- The algebra map out of a path algebra with the given values on paths. -/
def pathLift : pathAlgebra k Q →ₐ[k] B := (pathLiftAux k F hcomp hzero hone).1

@[simp] theorem pathLift_ofPath (x : TauCeti.Quiver.TotalPath Q) :
    pathLift k F hcomp hzero hone (ofPath x) = F x :=
  (pathLiftAux k F hcomp hzero hone).2 x

end IntegralARC.Lift
