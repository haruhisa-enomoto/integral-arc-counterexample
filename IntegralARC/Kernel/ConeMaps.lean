module

public import IntegralARC.Kernel.ProjectiveClosedMap
public import StacksFrontier.Algebra.DGA.Cone

/-! # Maps out of a mapping cone

A pair of homogeneous maps `g : L → Y` of degree `n` and `κ : K → Y` of degree `n - 1` gives a
homogeneous map out of the cone of `f : K ⟶ L`. It is closed when `d g = ± g d` and
`d κ = ± (g f - κ d)` (`exists_coneHom`). If the resulting morphism vanishes in the homotopy
category, `g` and `κ` have explicit primitives (`exists_cone_primitive`). -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory DifferentialGradedModule

variable {R : Type} [CommRing R] {A : DifferentialGradedAlgebra.{0, 0} R}
  {K L Y : DifferentialGradedModule.{0, 0, 0} A} (f : K ⟶ L)

/-- The linear map `(l, k) ↦ g l + κ k` out of the cone. -/
def coneMap (g : L.M →ₗ[R] Y.M) (κ : K.M →ₗ[R] Y.M) : (coneModule f).M →ₗ[R] Y.M :=
  g ∘ₗ LinearMap.fst R L.M K.M + κ ∘ₗ LinearMap.snd R L.M K.M

theorem coneMap_apply (g : L.M →ₗ[R] Y.M) (κ : K.M →ₗ[R] Y.M) (x : L.M × K.M) :
    coneMap f g κ x = g x.1 + κ x.2 := rfl

theorem coneMap_mem {n : ℤ} {g : L.M →ₗ[R] Y.M} {κ : K.M →ₗ[R] Y.M}
    (hg : g ∈ HomogeneousMap A L Y n) (hκ : κ ∈ HomogeneousMap A K Y (n - 1)) :
    coneMap f g κ ∈ HomogeneousMap A (coneModule f) Y n := by
  refine ⟨fun i x hx ↦ ?_, fun a x ↦ ?_⟩
  · have hx' := (coneGrading_mem i x).mp hx
    refine Submodule.add_mem _ (hg.1 i x.1 hx'.1) ?_
    have := hκ.1 (i + 1) x.2 hx'.2
    rwa [show i + 1 + (n - 1) = i + n by ring] at this
  · change g (MulOpposite.op a • x.1) + κ (MulOpposite.op a • x.2) = _
    rw [hg.2, hκ.2]
    exact (smul_add _ _ _).symm

/-- **Closed maps out of a cone.** -/
theorem exists_coneHom {n : ℤ} {g : L.M →ₗ[R] Y.M} {κ : K.M →ₗ[R] Y.M}
    (hg : g ∈ HomogeneousMap A L Y n) (hκ : κ ∈ HomogeneousMap A K Y (n - 1))
    (hgd : ∀ l, Y.d (g l) = (n.negOnePow : ℤ) • g (L.d l))
    (hκd : ∀ k, Y.d (κ k) = (n.negOnePow : ℤ) • (g (f.toFun k) - κ (K.d k))) :
    ∃ F : coneModule f ⟶ Y.shift n, F.toFun = coneMap f g κ := by
  refine (homogeneousMapDifferential_eq_zero_iff_exists_hom_shift A (coneModule f) Y n
    ⟨_, coneMap_mem f hg hκ⟩).mp ?_
  apply Subtype.ext
  refine LinearMap.ext fun x ↦ ?_
  change Y.d (coneMap f g κ x) -
    DifferentialGraded.gradedSign R n • coneMap f g κ ((coneModule f).d x) = 0
  rw [← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul]
  change Y.d (g x.1 + κ x.2) - (n.negOnePow : ℤ) • (g (L.d x.1 + f.toFun x.2) + κ (-K.d x.2)) = 0
  rw [map_add, hgd, hκd, map_add, map_neg]
  simp only [smul_add, smul_sub, smul_neg]
  abel

/-- **Null-homotopic maps out of a cone.** If the morphism given by `g` and `κ` vanishes in the
homotopy category, then `g = d G ± G d` and `κ = d T ± (G f - T d)`. -/
theorem exists_cone_primitive {n : ℤ} {g : L.M →ₗ[R] Y.M} {κ : K.M →ₗ[R] Y.M}
    (hg : g ∈ HomogeneousMap A L Y n) (hκ : κ ∈ HomogeneousMap A K Y (n - 1))
    {F : coneModule f ⟶ Y.shift n} (hF : F.toFun = coneMap f g κ)
    (h0 : (toHomotopyCategory A).map F = 0) :
    ∃ G ∈ HomogeneousMap A L Y (n - 1), ∃ T ∈ HomogeneousMap A K Y (n - 1 - 1),
      (∀ l, g l = Y.d (G l) + (n.negOnePow : ℤ) • G (L.d l)) ∧
      ∀ k, κ k = Y.d (T k) + (n.negOnePow : ℤ) • (G (f.toFun k) - T (K.d k)) := by
  have h0' : (toHomotopyCategory A).map F =
      (toHomotopyCategory A).map (0 : coneModule f ⟶ Y.shift n) := by
    rw [h0, Functor.map_zero]
  obtain ⟨c, hc⟩ := (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential A
    (f := ⟨_, coneMap_mem f hg hκ⟩) (g := 0) hF rfl).mp h0'
  have hcx : ∀ x : L.M × K.M, coneMap f g κ x =
      Y.d (c.val x) + (n.negOnePow : ℤ) • c.val ((coneModule f).d x) := fun x ↦ by
    have := LinearMap.congr_fun hc x
    change Y.d (c.val x) - DifferentialGraded.gradedSign R (n - 1) • c.val ((coneModule f).d x) =
      coneMap f g κ x - 0 at this
    rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
      Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg, neg_smul,
      sub_neg_eq_add] at this
    exact this.symm
  refine ⟨c.val ∘ₗ LinearMap.inl R L.M K.M, ⟨fun i l hl ↦ ?_, fun a l ↦ ?_⟩,
    c.val ∘ₗ LinearMap.inr R L.M K.M, ⟨fun i k hk ↦ ?_, fun a k ↦ ?_⟩, fun l ↦ ?_, fun k ↦ ?_⟩
  · exact c.2.1 i (l, 0) ((coneGrading_mem i (l, 0)).mpr ⟨hl, Submodule.zero_mem _⟩)
  · have h := c.2.2 a ((l, 0) : (coneModule f).M)
    have he : (MulOpposite.op a • ((l, 0) : (coneModule f).M)) =
        ((MulOpposite.op a • l, 0) : L.M × K.M) := Prod.ext rfl (smul_zero _)
    exact (congrArg c.val he).symm.trans h
  · have := c.2.1 (i - 1) (0, k) ((coneGrading_mem (i - 1) (0, k)).mpr
      ⟨Submodule.zero_mem _, by rwa [sub_add_cancel]⟩)
    rwa [show i - 1 + (n - 1) = i + (n - 1 - 1) by ring] at this
  · have h := c.2.2 a ((0, k) : (coneModule f).M)
    have he : (MulOpposite.op a • ((0, k) : (coneModule f).M)) =
        ((0, MulOpposite.op a • k) : L.M × K.M) := Prod.ext (smul_zero _) rfl
    exact (congrArg c.val he).symm.trans h
  · have := hcx (l, 0)
    rw [coneMap_apply, map_zero, add_zero] at this
    rw [this]
    change _ = _ + _ • c.val (L.d l, 0)
    congr 2
    change c.val (L.d l + f.toFun 0, -K.d 0) = _
    simp only [map_zero, add_zero, neg_zero]
  · have := hcx (0, k)
    rw [coneMap_apply, map_zero, zero_add] at this
    rw [this]
    change _ = _ + _ • (c.val (f.toFun k, 0) - c.val (0, K.d k))
    congr 2
    change c.val (L.d 0 + f.toFun k, -K.d k) = _
    rw [map_zero, zero_add, show c.val (f.toFun k, 0) - c.val (0, K.d k) =
      c.val (((f.toFun k, 0) : (coneModule f).M) - ((0, K.d k) : (coneModule f).M)) from
        (map_sub c.val _ _).symm]
    congr 1
    exact Prod.ext (sub_zero _).symm (zero_sub _).symm

/-- **Maps out of a cone with primitives are null-homotopic**: the converse of
`exists_cone_primitive`. -/
theorem cone_null_of_primitive {n : ℤ} {g : L.M →ₗ[R] Y.M} {κ : K.M →ₗ[R] Y.M}
    {F : coneModule f ⟶ Y.shift n} (hF : F.toFun = coneMap f g κ)
    {G : L.M →ₗ[R] Y.M} (hG : G ∈ HomogeneousMap A L Y (n - 1))
    {T : K.M →ₗ[R] Y.M} (hT : T ∈ HomogeneousMap A K Y (n - 1 - 1))
    (hg : ∀ l, g l = Y.d (G l) + (n.negOnePow : ℤ) • G (L.d l))
    (hκ : ∀ k, κ k = Y.d (T k) + (n.negOnePow : ℤ) • (G (f.toFun k) - T (K.d k))) :
    (toHomotopyCategory A).map F = 0 := by
  have hgm : g ∈ HomogeneousMap A L Y n := by
    refine ⟨fun i l hl ↦ ?_, fun a l ↦ ?_⟩
    · have := F.map_grading i (l, 0) ((coneGrading_mem i (l, 0)).mpr ⟨hl, Submodule.zero_mem _⟩)
      rw [show F.toFun (l, 0) = g l from (LinearMap.congr_fun hF (l, 0)).trans (by
        rw [coneMap_apply, map_zero, add_zero])] at this
      exact this
    · have h := F.map_smul ((l, 0) : (coneModule f).M) a
      have he : (MulOpposite.op a • ((l, 0) : (coneModule f).M)) =
          ((MulOpposite.op a • l, 0) : L.M × K.M) := Prod.ext rfl (smul_zero _)
      have e1 : F.toFun ((MulOpposite.op a • l, 0) : L.M × K.M) = g (MulOpposite.op a • l) :=
        (LinearMap.congr_fun hF _).trans (by rw [coneMap_apply, map_zero, add_zero])
      have e2 : F.toFun ((l, 0) : L.M × K.M) = g l :=
        (LinearMap.congr_fun hF _).trans (by rw [coneMap_apply, map_zero, add_zero])
      rw [← e1, ← e2, ← he]
      exact h
  have hκm : κ ∈ HomogeneousMap A K Y (n - 1) := by
    refine ⟨fun i k hk ↦ ?_, fun a k ↦ ?_⟩
    · have := F.map_grading (i - 1) (0, k) ((coneGrading_mem (i - 1) (0, k)).mpr
        ⟨Submodule.zero_mem _, by rwa [sub_add_cancel]⟩)
      rw [show F.toFun (0, k) = κ k from (LinearMap.congr_fun hF (0, k)).trans (by
        rw [coneMap_apply, map_zero, zero_add])] at this
      change κ k ∈ Y.grading (i - 1 + n) at this
      rwa [show i - 1 + n = i + (n - 1) by ring] at this
    · have h := F.map_smul ((0, k) : (coneModule f).M) a
      have he : (MulOpposite.op a • ((0, k) : (coneModule f).M)) =
          ((0, MulOpposite.op a • k) : L.M × K.M) := Prod.ext (smul_zero _) rfl
      have e1 : F.toFun ((0, MulOpposite.op a • k) : L.M × K.M) = κ (MulOpposite.op a • k) :=
        (LinearMap.congr_fun hF _).trans (by rw [coneMap_apply, map_zero, zero_add])
      have e2 : F.toFun ((0, k) : L.M × K.M) = κ k :=
        (LinearMap.congr_fun hF _).trans (by rw [coneMap_apply, map_zero, zero_add])
      rw [← e1, ← e2, ← he]
      exact h
  have h0 : (toHomotopyCategory A).map F =
      (toHomotopyCategory A).map (0 : coneModule f ⟶ Y.shift n) := by
    refine (toHomotopyCategory_map_eq_iff_exists_homogeneousMapDifferential A
      (f := ⟨_, coneMap_mem f hgm hκm⟩) (g := 0) hF rfl).mpr
      ⟨⟨coneMap f G T, coneMap_mem f hG hT⟩, ?_⟩
    refine LinearMap.ext fun x ↦ ?_
    change Y.d (coneMap f G T x) - DifferentialGraded.gradedSign R (n - 1) •
      coneMap f G T ((coneModule f).d x) = coneMap f g κ x - 0
    rw [sub_zero, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
      Int.negOnePow_sub, Int.negOnePow_one, mul_neg, mul_one, Units.val_neg, neg_smul,
      sub_neg_eq_add]
    change Y.d (G x.1 + T x.2) + (n.negOnePow : ℤ) • (G (L.d x.1 + f.toFun x.2) + T (-K.d x.2)) =
      g x.1 + κ x.2
    rw [hg, hκ, map_add, map_add, map_neg]
    simp only [smul_add, smul_sub, smul_neg]
    abel
  rw [h0, Functor.map_zero]

end IntegralARC.Kernel
