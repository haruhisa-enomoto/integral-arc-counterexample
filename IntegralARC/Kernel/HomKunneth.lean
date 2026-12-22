module

public import IntegralARC.Kernel.KunnethTensor
public import StacksFrontier.Algebra.DifferentialGraded.Module.InternalHom

/-! # Hom Künneth for an induced kernel

Let `M` be a `B`-bimodule, `U` a right `B`-module and `Z` a right `W`-module with a finite
homogeneous basis over the base ring. For the `(B ⊗ W)`-bimodule `N₀ = M ⊠ W` the internal Hom
`Hom_{B ⊗ W}(N₀, U ⊠ Z)` is `Hom_B(M, U) ⊠ Z`, sending `h ⊗ z` to
`m ⊗ w ↦ (-1)^{|z| |m|} h(m) ⊗ z w`. -/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory MulOpposite IntegralARC.Lift
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule DifferentialGraded.Bimodule
open scoped TensorProduct DirectSum

variable {R : Type} [CommRing R]

section Phi

variable {B W : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra B B))
  (U : DifferentialGradedModule.{0, 0, 0} B) (Z : DifferentialGradedModule.{0, 0, 0} W)

/-- The induced kernel `M ⊠ W` over `B ⊗ W`. -/
abbrev indK (W : DifferentialGradedAlgebra.{0, 0} R) : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra (tensorProduct B W) (tensorProduct B W)) :=
  extK M (regΔ W)

/-- The underlying linear map of `Φ(h, z)`: `m ⊗ w ↦ (-1)^{q |m|} h(m) ⊗ z w`. -/
def phiLin {p q : ℤ} (f : HomogeneousMap B (bimG M).rightModule U p) (z : Z.grading q) :
    M.M ⊗[R] (regΔ W).M →ₗ[R] U.M ⊗[R] Z.M :=
  TensorProduct.map (f.val ∘ₗ koszulPower M q)
    ((rmulBil Z).flip z.1 ∘ₗ (regToTensorEquiv W).toLinearMap)

theorem phiLin_tmul {p q a : ℤ} (f : HomogeneousMap B (bimG M).rightModule U p) (z : Z.grading q)
    {m : M.M} (hm : m ∈ M.grading a) (w : (regΔ W).M) :
    phiLin M U Z f z (m ⊗ₜ[R] w) =
      ((q * a).negOnePow : ℤ) • (f.val m ⊗ₜ[R] (op (regToTensorEquiv W w) • z.1)) := by
  rw [phiLin, TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
    show m = ((⟨m, hm⟩ : M.grading a) : M.M) from rfl, koszulPower_apply_coe M q a ⟨m, hm⟩,
    map_zsmul, ← Int.cast_smul_eq_zsmul R, TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul]
  rfl

/-- Right multiplication on `U ⊠ Z`, on the plain tensor product. -/
def rmulX : (tensorProduct B W).A →ₗ[R] U.M ⊗[R] Z.M →ₗ[R] U.M ⊗[R] Z.M :=
  rmulBil (dgExtModule U Z)

theorem rmulX_tmul {t q : ℤ} (c₁ : B.grading t) (c₂ : W.A) (u : U.M) {z : Z.M}
    (hz : z ∈ Z.grading q) :
    rmulX U Z (tens c₁.1 c₂) (u ⊗ₜ[R] z) = ((t * q).negOnePow : ℤ) • ((op c₁.1 • u) ⊗ₜ[R] (op c₂ • z)) :=
  dgExtModule_smul_tmul U Z c₁ c₂ u ⟨z, hz⟩

theorem rmulG_regΔ (c : W.A) (x : (regΔ W).M) :
    rmulG (regΔ W) c x = (regToTensorEquiv W).symm (regToTensorEquiv W x * c) := by
  rw [rmulG_eq, envG, opp_symm_one]
  exact regToTensor_right_smul W c x

theorem actG_regΔ {n p : ℤ} (a : W.grading n) {x : (regΔ W).M} (hx : x ∈ (regΔ W).grading p) :
    actG (regΔ W) a.1 x = (regToTensorEquiv W).symm (a.1 * regToTensorEquiv W x) := by
  rw [actG_apply (regΔ W) a hx]
  erw [regToTensor_left_smul W a ⟨x, hx⟩]
  rw [Units.smul_def, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
    Int.negOnePow_even _ ⟨n * p, rfl⟩, Units.val_one, one_smul]

theorem phiLin_mem {p q : ℤ} (f : HomogeneousMap B (bimG M).rightModule U p) (z : Z.grading q)
    (i : ℤ) (x : M.M ⊗[R] (regΔ W).M) (hx : x ∈ dgExtGrading M (regΔ W) i) :
    phiLin M U Z f z x ∈ dgExtGrading U Z (i + (p + q)) := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hx
  rintro _ ⟨a, b, m, w, hm, hw, rfl, rfl⟩
  rw [phiLin_tmul M U Z f z hm w]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have h1 : f.val m ∈ U.grading (a + p) := f.2.1 a m hm
  have h2 : op (regToTensorEquiv W w) • z.1 ∈ Z.grading (q + b) := Z.smul_mem q b z.1 _ z.2 hw
  have := dgExtTmul_mem U Z h1 h2
  rwa [show a + p + (q + b) = a + b + (p + q) by ring] at this

theorem phiLin_right_tmul {p q : ℤ} (f : HomogeneousMap B (bimG M).rightModule U p)
    (z : Z.grading q) {t s a l : ℤ} (c₁ : B.grading t) (c₂ : W.grading s) {m : M.M}
    (hm : m ∈ M.grading a) {w : (regΔ W).M} (hw : w ∈ (regΔ W).grading l) :
    phiLin M U Z f z (rmulK M (regΔ W) (tens c₁.1 c₂.1) (m ⊗ₜ[R] w)) =
      rmulX U Z (tens c₁.1 c₂.1) (phiLin M U Z f z (m ⊗ₜ[R] w)) := by
  rw [rmulK_tmul M (regΔ W) c₁ c₂.1 m hw, map_zsmul,
    phiLin_tmul M U Z f z (rmulG_mem M c₁ hm), phiLin_tmul M U Z f z hm, rmulG_regΔ, map_zsmul]
  have hz : op (regToTensorEquiv W w) • z.1 ∈ Z.grading (q + l) := Z.smul_mem q l z.1 _ z.2 hw
  have hf : f.val (rmulG M c₁.1 m) = op c₁.1 • f.val m := f.2.2 c₁.1 m
  rw [rmulX_tmul U Z c₁ c₂.1 (f.val m) hz, hf, LinearEquiv.apply_symm_apply]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg (fun u : ℤˣ ↦ (u : ℤ) • _) ((Int.negOnePow_eq_iff _ _).mpr ⟨0, by ring⟩)

theorem phiLin_right {p q : ℤ} (f : HomogeneousMap B (bimG M).rightModule U p)
    (z : Z.grading q) (c : (tensorProduct B W).A) (x : M.M ⊗[R] (regΔ W).M) :
    phiLin M U Z f z (rmulK M (regΔ W) c x) =
      rmulX U Z c (phiLin M U Z f z x) := by
  induction c using dgaTensor_induction B W with
  | hzero => simp only [map_zero, LinearMap.zero_apply]
  | hadd c c' hc hc' => simp only [map_add, LinearMap.add_apply, hc, hc']
  | htmul t s c₁ c₂ =>
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul m w =>
      induction m using DirectSum.Decomposition.inductionOn M.grading with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | @homogeneous a m =>
        induction w using DirectSum.Decomposition.inductionOn (regΔ W).grading with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
        | @homogeneous l w => exact phiLin_right_tmul M U Z f z c₁ c₂ m.2 w.2

/-- **`Φ(h, z)`** as a homogeneous map `M ⊠ W → U ⊠ Z` of degree `p + q`. -/
def phiHom {p q : ℤ} (f : HomogeneousMap B (bimG M).rightModule U p) (z : Z.grading q) :
    HomogeneousMap (tensorProduct B W) (bimG (indK M W)).rightModule (dgExtModule U Z) (p + q) :=
  ⟨phiLin M U Z f z, fun i x hx ↦ phiLin_mem M U Z f z i x hx,
    fun c x ↦ phiLin_right M U Z f z c x⟩

/-- `Φ` is bilinear. -/
def phiBil (p q : ℤ) : HomogeneousMap B (bimG M).rightModule U p →ₗ[R] Z.grading q →ₗ[R]
    HomogeneousMap (tensorProduct B W) (bimG (indK M W)).rightModule (dgExtModule U Z) (p + q) :=
  LinearMap.mk₂ R (phiHom M U Z)
    (fun f f' z ↦ Subtype.ext (by
      change phiLin M U Z (f + f') z = phiLin M U Z f z + phiLin M U Z f' z
      simp only [phiLin, Submodule.coe_add, LinearMap.add_comp, TensorProduct.map_add_left]))
    (fun r f z ↦ Subtype.ext (by
      change phiLin M U Z (r • f) z = r • phiLin M U Z f z
      simp only [phiLin, Submodule.coe_smul, LinearMap.smul_comp, TensorProduct.map_smul_left]))
    (fun f z z' ↦ Subtype.ext (by
      change phiLin M U Z f (z + z') = phiLin M U Z f z + phiLin M U Z f z'
      simp only [phiLin, Submodule.coe_add, map_add, LinearMap.add_comp,
        TensorProduct.map_add_right]))
    (fun r f z ↦ Subtype.ext (by
      change phiLin M U Z f (r • z) = r • phiLin M U Z f z
      simp only [phiLin, Submodule.coe_smul, map_smul, LinearMap.smul_comp,
        TensorProduct.map_smul_right]))

end Phi

section Fwd

variable {B W : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra B B))
  (U : DifferentialGradedModule.{0, 0, 0} B) (Z : DifferentialGradedModule.{0, 0, 0} W)
  (H : HomModuleData B B (bimG M).rightModule U (bimG M).leftAction)
  (H₀ : HomModuleData (tensorProduct B W) (tensorProduct B W) (bimG (indK M W)).rightModule
    (dgExtModule U Z) (bimG (indK M W)).leftAction)

/-- The forward map on homogeneous pieces. -/
def fwdPieceH (p q : ℤ) : H.module.grading p →ₗ[R] Z.grading q →ₗ[R] H₀.module.M :=
  LinearMap.compr₂ (phiBil M U Z p q ∘ₗ (H.homogeneousEquiv p).toLinearMap)
    ((H₀.module.grading (p + q)).subtype ∘ₗ (H₀.homogeneousEquiv (p + q)).symm.toLinearMap)

/-- The forward map, bilinear. -/
def lamH : H.module.M →ₗ[R] Z.M →ₗ[R] H₀.module.M :=
  DirectSum.toModule R ℤ _ (fun p ↦ LinearMap.flip
      (DirectSum.toModule R ℤ _ (fun q ↦ (fwdPieceH M U Z H H₀ p q).flip) ∘ₗ
        (DirectSum.decomposeLinearEquiv Z.grading).toLinearMap)) ∘ₗ
    (DirectSum.decomposeLinearEquiv H.module.grading).toLinearMap

theorem lamH_of_mem {p q : ℤ} {h : H.module.M} (hh : h ∈ H.module.grading p) {z : Z.M}
    (hz : z ∈ Z.grading q) : lamH M U Z H H₀ h z = fwdPieceH M U Z H H₀ p q ⟨h, hh⟩ ⟨z, hz⟩ := by
  have e1 : (DirectSum.decomposeLinearEquiv H.module.grading) h =
      DirectSum.lof R ℤ (fun i ↦ H.module.grading i) p ⟨h, hh⟩ := by
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem H.module.grading hh]; rfl
  have e2 : (DirectSum.decomposeLinearEquiv Z.grading) z =
      DirectSum.lof R ℤ (fun i ↦ Z.grading i) q ⟨z, hz⟩ := by
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem Z.grading hz]; rfl
  simp only [lamH, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e1, DirectSum.toModule_lof,
    LinearMap.flip_apply, e2]

/-- The forward map `Hom_B(M, U) ⊠ Z → Hom_{B ⊗ W}(M ⊠ W, U ⊠ Z)`. -/
def fwdH : H.module.M ⊗[R] Z.M →ₗ[R] H₀.module.M := TensorProduct.lift (lamH M U Z H H₀)

theorem fwdH_tmul {p q : ℤ} (h : H.module.grading p) (z : Z.grading q) :
    fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1) =
      ((H₀.homogeneousEquiv (p + q)).symm (phiHom M U Z (H.homogeneousEquiv p h) z) :
        H₀.module.M) := by
  rw [fwdH, TensorProduct.lift.tmul, lamH_of_mem M U Z H H₀ h.2 z.2]
  rfl

theorem fwdH_mem (n : ℤ) (y : H.module.M ⊗[R] Z.M) (hy : y ∈ dgExtGrading H.module Z n) :
    fwdH M U Z H H₀ y ∈ H₀.module.grading n := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hy
  rintro _ ⟨p, q, h, z, hh, hz, rfl, rfl⟩
  rw [show h = (⟨h, hh⟩ : H.module.grading p).1 from rfl,
    show z = (⟨z, hz⟩ : Z.grading q).1 from rfl, fwdH_tmul]
  exact Subtype.property _

/-- Two homogeneous elements of the internal Hom out of `M ⊠ W` agree once their maps agree on
pure tensors of homogeneous elements. -/
theorem H₀_eq {k : ℤ} {g₁ g₂ : H₀.module.M} (h₁ : g₁ ∈ H₀.module.grading k)
    (h₂ : g₂ ∈ H₀.module.grading k)
    (h : ∀ (a l : ℤ) (m : M.M) (_ : m ∈ M.grading a) (w : (regΔ W).M) (_ : w ∈ (regΔ W).grading l),
      (H₀.homogeneousEquiv k ⟨g₁, h₁⟩).val (m ⊗ₜ[R] w) =
        (H₀.homogeneousEquiv k ⟨g₂, h₂⟩).val (m ⊗ₜ[R] w)) : g₁ = g₂ := by
  have : (⟨g₁, h₁⟩ : H₀.module.grading k) = ⟨g₂, h₂⟩ := by
    apply (H₀.homogeneousEquiv k).injective
    apply Subtype.ext
    let F₁ : M.M ⊗[R] (regΔ W).M →ₗ[R] U.M ⊗[R] Z.M := (H₀.homogeneousEquiv k ⟨g₁, h₁⟩).val
    let F₂ : M.M ⊗[R] (regΔ W).M →ₗ[R] U.M ⊗[R] Z.M := (H₀.homogeneousEquiv k ⟨g₂, h₂⟩).val
    change F₁ = F₂
    refine TensorProduct.ext' fun m w ↦ ?_
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
    | @homogeneous a m =>
      induction w using DirectSum.Decomposition.inductionOn (regΔ W).grading with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
      | @homogeneous l w => exact h a l m.1 m.2 w.1 w.2
  exact congrArg Subtype.val this

theorem evalH₀_congr {k k' : ℤ} (hk : k = k') {g : H₀.module.M} (hg : g ∈ H₀.module.grading k)
    (hg' : g ∈ H₀.module.grading k') (x : M.M ⊗[R] (regΔ W).M) :
    (H₀.homogeneousEquiv k ⟨g, hg⟩).val x = (H₀.homogeneousEquiv k' ⟨g, hg'⟩).val x := by
  subst hk; rfl

theorem evalH₀_fwdH {p q : ℤ} (h : H.module.grading p) (z : Z.grading q)
    (hg : fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1) ∈ H₀.module.grading (p + q))
    (x : M.M ⊗[R] (regΔ W).M) :
    (H₀.homogeneousEquiv (p + q) ⟨_, hg⟩).val x = phiLin M U Z (H.homogeneousEquiv p h) z x := by
  have e : (⟨_, hg⟩ : H₀.module.grading (p + q)) =
      (H₀.homogeneousEquiv (p + q)).symm (phiHom M U Z (H.homogeneousEquiv p h) z) :=
    Subtype.ext (fwdH_tmul M U Z H H₀ h z)
  rw [e, LinearEquiv.apply_symm_apply]
  rfl

theorem H_smul_apply {p t a : ℤ} (h : H.module.grading p) (c₁ : B.grading t) {m : M.M}
    (hm : m ∈ M.grading a) (hh : op c₁.1 • h.1 ∈ H.module.grading (p + t)) :
    (H.homogeneousEquiv (p + t) ⟨_, hh⟩).val m = (H.homogeneousEquiv p h).val (actG M c₁.1 m) := by
  have e := H.map_smul p t a h c₁ ⟨m, hm⟩
  erw [leftAction_val B B (bimG M) t a c₁ ⟨m, hm⟩] at e
  exact e

theorem H₀_smul_apply {n m' p : ℤ} (g : H₀.module.grading n) (c : (tensorProduct B W).grading m')
    {x : M.M ⊗[R] (regΔ W).M} (hx : x ∈ dgExtGrading M (regΔ W) p)
    (hg : op c.1 • g.1 ∈ H₀.module.grading (n + m')) :
    (H₀.homogeneousEquiv (n + m') ⟨_, hg⟩).val x =
      (H₀.homogeneousEquiv n g).val (actE M (regΔ W) c.1 x) := by
  have e := H₀.map_smul n m' p g c ⟨x, hx⟩
  erw [leftAction_val (tensorProduct B W) (tensorProduct B W) (bimG (indK M W)) m' p c ⟨x, hx⟩] at e
  exact e

theorem fwdH_smul_tmul {p q t s : ℤ} (h : H.module.grading p) (z : Z.grading q)
    (c₁ : B.grading t) (c₂ : W.grading s) :
    fwdH M U Z H H₀ (rmulX H.module Z (tens c₁.1 c₂.1) (h.1 ⊗ₜ[R] z.1)) =
      rmulBil H₀.module (tens c₁.1 c₂.1) (fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1)) := by
  have hc : tens c₁.1 c₂.1 ∈ (tensorProduct B W).grading (t + s) :=
    tmul_mem_grading B W t s _ _ c₁.2 c₂.2
  have hz' : op c₂.1 • z.1 ∈ Z.grading (q + s) := Z.smul_mem q s z.1 c₂.1 z.2 c₂.2
  have hh' : op c₁.1 • h.1 ∈ H.module.grading (p + t) := H.module.smul_mem p t h.1 c₁.1 h.2 c₁.2
  have hg : fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1) ∈ H₀.module.grading (p + q) :=
    fwdH_mem M U Z H H₀ _ _ (dgExtTmul_mem H.module Z h.2 z.2)
  have hg' : fwdH M U Z H H₀ ((op c₁.1 • h.1) ⊗ₜ[R] (op c₂.1 • z.1)) ∈
      H₀.module.grading (p + t + (q + s)) :=
    fwdH_mem M U Z H H₀ _ _ (dgExtTmul_mem H.module Z hh' hz')
  rw [rmulX_tmul H.module Z c₁ c₂.1 h.1 z.2, map_zsmul]
  have hL : ((t * q).negOnePow : ℤ) • fwdH M U Z H H₀ ((op c₁.1 • h.1) ⊗ₜ[R] (op c₂.1 • z.1)) ∈
      H₀.module.grading (p + q + (t + s)) := by
    refine Submodule.smul_of_tower_mem _ _ ?_
    rwa [show p + q + (t + s) = p + t + (q + s) by ring]
  have hR : op (tens c₁.1 c₂.1) • fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1) ∈
      H₀.module.grading (p + q + (t + s)) :=
    H₀.module.smul_mem _ _ _ _ hg hc
  refine H₀_eq M U Z H₀ hL hR fun a l m hm w hw ↦ ?_
  have e1 : (⟨_, hL⟩ : H₀.module.grading (p + q + (t + s))) =
      ((t * q).negOnePow : ℤ) • ⟨_, (show p + q + (t + s) = p + t + (q + s) by ring) ▸ hg'⟩ := rfl
  rw [e1, map_zsmul]
  change ((t * q).negOnePow : ℤ) • (H₀.homogeneousEquiv (p + q + (t + s)) ⟨_, _⟩).val (m ⊗ₜ[R] w) = _
  rw [evalH₀_congr M U Z H₀ (show p + q + (t + s) = p + t + (q + s) by ring) _ hg',
    evalH₀_fwdH M U Z H H₀ ⟨_, hh'⟩ ⟨_, hz'⟩ hg']
  have hR' := H₀_smul_apply M U Z H₀ ⟨_, hg⟩ ⟨_, hc⟩ (dgExtTmul_mem M (regΔ W) hm hw) hR
  erw [hR']
  rw [evalH₀_fwdH M U Z H H₀ h z hg, actE_tmul M (regΔ W) c₁ c₂ hm hw]
  rw [map_zsmul, phiLin_tmul M U Z _ z (actG_mem M c₁ hm), phiLin_tmul M U Z _ _ hm,
    H_smul_apply M U H h c₁ hm hh', actG_regΔ c₂ hw, LinearEquiv.apply_symm_apply, op_mul, mul_smul]
  simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  have key : ∀ (x : U.M ⊗[R] Z.M) (u v w' : ℤˣ), u * v = w' → (u : ℤ) • (v : ℤ) • x = (w' : ℤ) • x :=
    fun x u v w' huv ↦ by rw [smul_smul, ← Units.val_mul, huv]
  exact key _ _ _ _ (by rw [← Int.negOnePow_add]; exact (Int.negOnePow_eq_iff _ _).mpr ⟨0, by ring⟩)

theorem fwdH_smul (c : (tensorProduct B W).A) (x : H.module.M ⊗[R] Z.M) :
    fwdH M U Z H H₀ (rmulX H.module Z c x) = rmulBil H₀.module c (fwdH M U Z H H₀ x) := by
  induction c using dgaTensor_induction B W with
  | hzero => simp only [map_zero, LinearMap.zero_apply]
  | hadd c c' hc hc' => simp only [map_add, LinearMap.add_apply, hc, hc']
  | htmul t s c₁ c₂ =>
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul h z =>
      induction h using DirectSum.Decomposition.inductionOn H.module.grading with
      | zero => simp only [TensorProduct.zero_tmul, map_zero]
      | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, hu, hv]
      | @homogeneous p h =>
        induction z using DirectSum.Decomposition.inductionOn Z.grading with
        | zero => simp only [TensorProduct.tmul_zero, map_zero]
        | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, hu, hv]
        | @homogeneous q z => exact fwdH_smul_tmul M U Z H H₀ h z c₁ c₂

theorem negOnePow_ite (n : ℤ) : (n.negOnePow : ℤ) = if Even n then 1 else -1 := by
  split_ifs with h
  · rw [Int.negOnePow_even n h]; rfl
  · rw [Int.negOnePow_odd n (Int.not_even_iff_odd.mp h)]; rfl

theorem gradedSign_eq_negOnePow' (n : ℤ) : gradedSign R n = ((n.negOnePow : ℤ) : R) := by
  unfold gradedSign
  rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hnat : Even (k + k).natAbs := by
      have : (k + k).natAbs = 2 * k.natAbs := by omega
      rw [this]; exact even_two_mul _
    rw [hnat.neg_one_pow, Int.negOnePow_even _ ⟨k, rfl⟩]; simp
  · have hnat : Odd (2 * k + 1).natAbs := by
      obtain hk | hk := le_or_gt (0 : ℤ) (2 * k + 1)
      · exact ⟨k.natAbs, by omega⟩
      · exact ⟨(-k - 1).natAbs, by omega⟩
    rw [hnat.neg_one_pow, Int.negOnePow_odd _ ⟨k, rfl⟩]; simp

theorem evalH₀_d {k : ℤ} {g : H₀.module.M} (hg : g ∈ H₀.module.grading k)
    (hg' : H₀.module.d g ∈ H₀.module.grading (k + 1)) (x : M.M ⊗[R] (regΔ W).M) :
    (H₀.homogeneousEquiv (k + 1) ⟨_, hg'⟩).val x =
      (dgExtModule U Z).d ((H₀.homogeneousEquiv k ⟨g, hg⟩).val x) -
        ((k.negOnePow : ℤ) • (H₀.homogeneousEquiv k ⟨g, hg⟩).val ((dgExtModule M (regΔ W)).d x)) := by
  have e := H₀.map_d k ⟨g, hg⟩
  have e' : (⟨_, hg'⟩ : H₀.module.grading (k + 1)) = H₀.module.gradedDifferential k ⟨g, hg⟩ := rfl
  rw [e', e]
  simp only [homogeneousMapDifferential, Submodule.coe_mk, gradedSign_eq_negOnePow',
    Int.cast_smul_eq_zsmul]
  rfl

theorem evalH_d {k : ℤ} (h : H.module.grading k)
    (hg' : H.module.d h.1 ∈ H.module.grading (k + 1)) (m : M.M) :
    (H.homogeneousEquiv (k + 1) ⟨_, hg'⟩).val m =
      U.d ((H.homogeneousEquiv k h).val m) -
        ((k.negOnePow : ℤ) • (H.homogeneousEquiv k h).val ((bimG M).rightModule.d m)) := by
  have e := H.map_d k h
  have e' : (⟨_, hg'⟩ : H.module.grading (k + 1)) = H.module.gradedDifferential k h := rfl
  rw [e', e]
  simp only [homogeneousMapDifferential, Submodule.coe_mk, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, gradedSign_eq_negOnePow', Int.cast_smul_eq_zsmul]

set_option linter.unusedSimpArgs false in
theorem fwdH_d_tmul {p q : ℤ} (h : H.module.grading p) (z : Z.grading q) :
    fwdH M U Z H H₀ (dgExtDifferential H.module Z (h.1 ⊗ₜ[R] z.1)) =
      H₀.module.d (fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1)) := by
  have hg : fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1) ∈ H₀.module.grading (p + q) :=
    fwdH_mem M U Z H H₀ _ _ (dgExtTmul_mem H.module Z h.2 z.2)
  have hdg := H₀.module.d_mem _ _ hg
  have hdh : H.module.d h.1 ∈ H.module.grading (p + 1) := H.module.d_mem _ _ h.2
  have hdz : Z.d z.1 ∈ Z.grading (q + 1) := Z.d_mem _ _ z.2
  have h1 : fwdH M U Z H H₀ (H.module.d h.1 ⊗ₜ[R] z.1) ∈ H₀.module.grading (p + 1 + q) :=
    fwdH_mem M U Z H H₀ _ _ (dgExtTmul_mem H.module Z hdh z.2)
  have h2 : fwdH M U Z H H₀ (h.1 ⊗ₜ[R] Z.d z.1) ∈ H₀.module.grading (p + (q + 1)) :=
    fwdH_mem M U Z H H₀ _ _ (dgExtTmul_mem H.module Z h.2 hdz)
  have e0 : dgExtDifferential H.module Z (h.1 ⊗ₜ[R] z.1) =
      H.module.d h.1 ⊗ₜ[R] z.1 + (p.negOnePow : ℤ) • (h.1 ⊗ₜ[R] Z.d z.1) :=
    dgExtDifferential_tmul H.module Z p h z.1
  have hL : fwdH M U Z H H₀ (dgExtDifferential H.module Z (h.1 ⊗ₜ[R] z.1)) ∈
      H₀.module.grading (p + q + 1) := by
    rw [e0, map_add, map_zsmul]
    refine add_mem ?_ (Submodule.smul_of_tower_mem _ _ ?_)
    · rwa [show p + q + 1 = p + 1 + q by ring]
    · rwa [show p + q + 1 = p + (q + 1) by ring]
  refine H₀_eq M U Z H₀ hL hdg fun a l m hm w hw ↦ ?_
  have e1 : (⟨_, hL⟩ : H₀.module.grading (p + q + 1)) =
      ⟨_, (show p + q + 1 = p + 1 + q by ring) ▸ h1⟩ +
        (p.negOnePow : ℤ) • ⟨_, (show p + q + 1 = p + (q + 1) by ring) ▸ h2⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, e0, map_add, map_zsmul]
  rw [e1, map_add, map_zsmul, Submodule.coe_add, Submodule.coe_smul_of_tower]
  erw [LinearMap.add_apply, LinearMap.smul_apply]
  rw [evalH₀_congr M U Z H₀ (show p + q + 1 = p + 1 + q by ring) _ h1,
    evalH₀_congr M U Z H₀ (show p + q + 1 = p + (q + 1) by ring) _ h2,
    evalH₀_fwdH M U Z H H₀ ⟨_, hdh⟩ z h1, evalH₀_fwdH M U Z H H₀ h ⟨_, hdz⟩ h2,
    evalH₀_d M U Z H₀ hg hdg, evalH₀_fwdH M U Z H H₀ h z hg]
  erw [evalH₀_fwdH M U Z H H₀ h z hg]
  have hdm : M.d m ∈ M.grading (a + 1) := M.d_mem _ _ hm
  have hdw : (regΔ W).d w ∈ (regΔ W).grading (l + 1) := (regΔ W).d_mem _ _ hw
  have hfm : (H.homogeneousEquiv p h).val m ∈ U.grading (a + p) := (H.homogeneousEquiv p h).2.1 a m hm
  have hwz : op (regToTensorEquiv W w) • z.1 ∈ Z.grading (q + l) := Z.smul_mem q l z.1 _ z.2 hw
  have eM : (dgExtModule M (regΔ W)).d (m ⊗ₜ[R] w) =
      M.d m ⊗ₜ[R] w + (a.negOnePow : ℤ) • (m ⊗ₜ[R] (regΔ W).d w) :=
    dgExtDifferential_tmul M (regΔ W) a ⟨m, hm⟩ w
  have eU : ∀ y : Z.M, (dgExtModule U Z).d ((H.homogeneousEquiv p h).val m ⊗ₜ[R] y) =
      U.d ((H.homogeneousEquiv p h).val m) ⊗ₜ[R] y +
        ((a + p).negOnePow : ℤ) • ((H.homogeneousEquiv p h).val m ⊗ₜ[R] Z.d y) :=
    fun y ↦ dgExtDifferential_tmul U Z (a + p) ⟨_, hfm⟩ y
  have eZ := Z.leibniz q l z.1 (regToTensorEquiv W w) z.2 hw
  rw [eM, map_add, map_zsmul, phiLin_tmul M U Z _ z hm, phiLin_tmul M U Z _ _ hm,
    phiLin_tmul M U Z _ z hm, phiLin_tmul M U Z _ z hdm, phiLin_tmul M U Z _ z hm]
  erw [map_zsmul]
  rw [eU, evalH_d M U H h hdh m, regToTensorEquiv_d, eZ]
  change (_ : U.M ⊗[R] Z.M) = _
  simp only [show (bimG M).rightModule.d m = M.d m from rfl]
  generalize U.d ((H.homogeneousEquiv p h).val m) = du
  generalize (H.homogeneousEquiv p h).val (M.d m) = u'
  generalize (H.homogeneousEquiv p h).val m = u
  generalize op (regToTensorEquiv W w) • z.1 = y
  generalize op (regToTensorEquiv W w) • Z.d z.1 = y'
  generalize op (W.d (regToTensorEquiv W w)) • z.1 = y''
  rcases em (Even p) with hp | hp <;> rcases em (Even q) with hq | hq <;>
    rcases em (Even a) with ha | ha <;>
    simp [negOnePow_ite, Int.even_add, Int.even_mul, Int.even_add_one, ← Int.not_even_iff_odd,
      hp, hq, ha, TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.sub_tmul,
      TensorProduct.tmul_neg, TensorProduct.neg_tmul, smul_add, smul_sub, neg_one_zsmul] <;>
    abel

theorem fwdH_d (x : H.module.M ⊗[R] Z.M) :
    fwdH M U Z H H₀ (dgExtDifferential H.module Z x) = H₀.module.d (fwdH M U Z H H₀ x) := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
  | tmul h z =>
    induction h using DirectSum.Decomposition.inductionOn H.module.grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add u v hu hv =>
      rw [TensorProduct.add_tmul, map_add, map_add, hu, hv, map_add, map_add]
    | @homogeneous p h =>
      induction z using DirectSum.Decomposition.inductionOn Z.grading with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add u v hu hv =>
        rw [TensorProduct.tmul_add, map_add, map_add, hu, hv, map_add, map_add]
      | @homogeneous q z => exact fwdH_d_tmul M U Z H H₀ h z

/-- The forward Hom Künneth map as a map of DG modules. -/
def homKunnethFwd : dgExtModule H.module Z ⟶ H₀.module :=
  DifferentialGradedModule.Hom.mk (fwdH M U Z H H₀)
    (fun x c ↦ fwdH_smul M U Z H H₀ c x)
    (fun n x hx ↦ fwdH_mem M U Z H H₀ n x hx)
    (LinearMap.ext fun x ↦ fwdH_d M U Z H H₀ x)

end Fwd

section Inv

/-- A finite homogeneous basis of a DG module, by vectors and coordinate functionals. -/
structure HomogBasis {W : DifferentialGradedAlgebra.{0, 0} R}
    (Z : DifferentialGradedModule.{0, 0, 0} W) (ι : Type) [Fintype ι] where
  deg : ι → ℤ
  vec : ι → Z.M
  vec_mem : ∀ i, vec i ∈ Z.grading (deg i)
  coord : ι → Z.M →ₗ[R] R
  coord_eq_zero : ∀ i q z, z ∈ Z.grading q → q ≠ deg i → coord i z = 0
  expand : ∀ z, ∑ i, coord i z • vec i = z

variable {B W : DifferentialGradedAlgebra.{0, 0} R} (M : DifferentialGradedModule.{0, 0, 0} (tensorAlgebra B B))
  (U : DifferentialGradedModule.{0, 0, 0} B) (Z : DifferentialGradedModule.{0, 0, 0} W)
  (H : HomModuleData B B (bimG M).rightModule U (bimG M).leftAction)
  (H₀ : HomModuleData (tensorProduct B W) (tensorProduct B W) (bimG (indK M W)).rightModule
    (dgExtModule U Z) (bimG (indK M W)).leftAction)
  {ι : Type} [Fintype ι] (E : HomogBasis Z ι)

/-- The `i`-th coordinate on the second factor. -/
def cI (i : ι) : U.M ⊗[R] Z.M →ₗ[R] U.M :=
  TensorProduct.lift ((LinearMap.lsmul R U.M).flip.compl₂ (E.coord i))

theorem cI_tmul (i : ι) (u : U.M) (z : Z.M) : cI U Z E i (u ⊗ₜ[R] z) = E.coord i z • u := rfl

theorem cI_mem (i : ι) {k : ℤ} {y : U.M ⊗[R] Z.M} (hy : y ∈ dgExtGrading U Z k) :
    cI U Z E i y ∈ U.grading (k - E.deg i) := by
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
    (fun r u _ hu ↦ by rw [map_smul]; exact Submodule.smul_mem _ r hu) hy
  rintro _ ⟨a, b, u, z, hu, hz, rfl, rfl⟩
  rw [cI_tmul]
  by_cases hb : b = E.deg i
  · subst hb
    rw [show a + E.deg i - E.deg i = a by ring]
    exact Submodule.smul_mem _ _ hu
  · rw [E.coord_eq_zero i b z hz hb, zero_smul]; exact zero_mem _

theorem cI_rmul (i : ι) {t : ℤ} (b : B.grading t) (y : U.M ⊗[R] Z.M) :
    cI U Z E i (rmulX U Z (tens b.1 1) y) = ((t * E.deg i).negOnePow : ℤ) • op b.1 • cI U Z E i y := by
  induction y using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv, smul_add]
  | tmul u z =>
    induction z using DirectSum.Decomposition.inductionOn Z.grading with
    | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
    | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz', smul_add]
    | @homogeneous q z =>
      rw [rmulX_tmul U Z b 1 u z.2, map_zsmul, cI_tmul, cI_tmul, MulOpposite.op_one, one_smul]
      by_cases hq : q = E.deg i
      · subst hq
        rw [show op b.1 • (E.coord i z.1 • u) = E.coord i z.1 • op b.1 • u from
          (rightMulLin U b.1).map_smul _ u]
      · simp only [E.coord_eq_zero i q z.1 z.2 hq, zero_smul, smul_zero]

/-- The unit of `W`, as an element of the diagonal bimodule. -/
def oneW (W : DifferentialGradedAlgebra.{0, 0} R) : (regΔ W).M := (regToTensorEquiv W).symm 1

theorem oneW_mem (W : DifferentialGradedAlgebra.{0, 0} R) : oneW W ∈ (regΔ W).grading 0 :=
  regToTensorEquiv_symm_mem W (SetLike.GradedOne.one_mem (A := W.grading))

/-- The `i`-th component of a map out of `M ⊠ W`, restricted along `M → M ⊠ W`. -/
def psiOf (i : ι) :
    (M.M ⊗[R] (regΔ W).M →ₗ[R] U.M ⊗[R] Z.M) →ₗ[R] (M.M →ₗ[R] U.M) where
  toFun L := cI U Z E i ∘ₗ L ∘ₗ (TensorProduct.mk R M.M (regΔ W).M).flip (oneW W) ∘ₗ
    koszulPower M (E.deg i)
  map_add' _ _ := LinearMap.ext fun _ ↦ map_add (cI U Z E i) _ _
  map_smul' r _ := LinearMap.ext fun _ ↦ map_smul (cI U Z E i) r _

theorem psiOf_apply (i : ι) (L : M.M ⊗[R] (regΔ W).M →ₗ[R] U.M ⊗[R] Z.M)
    {a : ℤ} {m : M.M} (hm : m ∈ M.grading a) :
    psiOf M U Z E i L m = ((E.deg i * a).negOnePow : ℤ) • cI U Z E i (L (m ⊗ₜ[R] oneW W)) := by
  change cI U Z E i (L (koszulPower M (E.deg i) m ⊗ₜ[R] oneW W)) = _
  rw [show m = ((⟨m, hm⟩ : M.grading a) : M.M) from rfl, koszulPower_apply_coe M (E.deg i) a ⟨m, hm⟩,
    ← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul', map_smul, map_smul,
    Int.cast_smul_eq_zsmul]

/-- A homogeneous element of the Hom side, as a plain linear map. -/
def gtil {n : ℤ} (g : H₀.module.grading n) : M.M ⊗[R] (regΔ W).M →ₗ[R] U.M ⊗[R] Z.M :=
  (H₀.homogeneousEquiv n g).val

theorem gtil_mem {n : ℤ} (g : H₀.module.grading n) (k : ℤ) {x : M.M ⊗[R] (regΔ W).M}
    (hx : x ∈ dgExtGrading M (regΔ W) k) : gtil M U Z H₀ g x ∈ dgExtGrading U Z (k + n) :=
  (H₀.homogeneousEquiv n g).2.1 k x hx

theorem gtil_right {n : ℤ} (g : H₀.module.grading n) (c : (tensorProduct B W).A)
    (x : M.M ⊗[R] (regΔ W).M) :
    gtil M U Z H₀ g (rmulK M (regΔ W) c x) = rmulX U Z c (gtil M U Z H₀ g x) :=
  (H₀.homogeneousEquiv n g).2.2 c x

theorem psiOf_mem (i : ι) {n : ℤ} (g : H₀.module.grading n) {a : ℤ} {m : M.M}
    (hm : m ∈ M.grading a) :
    psiOf M U Z E i (gtil M U Z H₀ g) m ∈ U.grading (a + (n - E.deg i)) := by
  rw [psiOf_apply M U Z E i _ hm]
  refine Submodule.smul_of_tower_mem _ _ ?_
  have h1 : gtil M U Z H₀ g (m ⊗ₜ[R] oneW W) ∈ dgExtGrading U Z (a + 0 + n) :=
    gtil_mem M U Z H₀ g (a + 0) (dgExtTmul_mem M (regΔ W) hm (oneW_mem W))
  have := cI_mem U Z E i h1
  rwa [show a + 0 + n - E.deg i = a + (n - E.deg i) by ring] at this

theorem psiOf_right_hom (i : ι) {n : ℤ} (g : H₀.module.grading n) {t : ℤ} (c : B.grading t)
    {a : ℤ} {m : M.M} (hm : m ∈ M.grading a) :
    psiOf M U Z E i (gtil M U Z H₀ g) (rmulG M c.1 m) =
      op c.1 • psiOf M U Z E i (gtil M U Z H₀ g) m := by
  rw [psiOf_apply M U Z E i _ (rmulG_mem M c hm), psiOf_apply M U Z E i _ hm]
  have e1 : rmulG M c.1 m ⊗ₜ[R] oneW W = rmulK M (regΔ W) (tens c.1 1) (m ⊗ₜ[R] oneW W) := by
    rw [rmulK_tmul M (regΔ W) c 1 m (oneW_mem W), rmulG_one, mul_zero, Int.negOnePow_zero,
      Units.val_one, one_smul]
  have e2 : gtil M U Z H₀ g (rmulK M (regΔ W) (tens c.1 1) (m ⊗ₜ[R] oneW W)) =
      rmulX U Z (tens c.1 1) (gtil M U Z H₀ g (m ⊗ₜ[R] oneW W)) :=
    gtil_right M U Z H₀ g (tens c.1 1) _
  rw [e1, e2, cI_rmul U Z E i c, show op c.1 • (((E.deg i * a).negOnePow : ℤ) •
      cI U Z E i (gtil M U Z H₀ g (m ⊗ₜ[R] oneW W))) =
      ((E.deg i * a).negOnePow : ℤ) • op c.1 •
        cI U Z E i (gtil M U Z H₀ g (m ⊗ₜ[R] oneW W)) from
    map_zsmul (rightMulLin U c.1) _ _]
  rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add]
  exact congrArg (fun u : ℤˣ ↦ (u : ℤ) • (_ : U.M)) ((Int.negOnePow_eq_iff _ _).mpr ⟨E.deg i * t, by ring⟩)

theorem psiOf_right (i : ι) {n : ℤ} (g : H₀.module.grading n) (c : B.A) (m : M.M) :
    psiOf M U Z E i (gtil M U Z H₀ g) (rmulG M c m) =
      op c • psiOf M U Z E i (gtil M U Z H₀ g) m := by
  induction c using DirectSum.Decomposition.inductionOn B.grading with
  | zero => simp only [rmulG, rightMulLin_apply, MulOpposite.op_zero, zero_smul, map_zero]
  | add c c' hc hc' =>
    simp only [rmulG, rightMulLin_apply, MulOpposite.op_add, add_smul, map_add] at hc hc' ⊢
    rw [hc, hc']
  | @homogeneous t c =>
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp only [map_zero, smul_zero]
    | add u v hu hv => simp only [map_add, hu, hv, smul_add]
    | @homogeneous a m => exact psiOf_right_hom M U Z H₀ E i g c m.2

/-- The `i`-th component of a homogeneous map out of `M ⊠ W`. -/
def psiHom (i : ι) (n : ℤ) :
    H₀.module.grading n →ₗ[R] HomogeneousMap B (bimG M).rightModule U (n - E.deg i) where
  toFun g := ⟨psiOf M U Z E i (gtil M U Z H₀ g), fun a m hm ↦ psiOf_mem M U Z H₀ E i g hm,
    fun c m ↦ psiOf_right M U Z H₀ E i g c m⟩
  map_add' g g' := Subtype.ext (by
    change psiOf M U Z E i (gtil M U Z H₀ (g + g')) =
      psiOf M U Z E i (gtil M U Z H₀ g) + psiOf M U Z E i (gtil M U Z H₀ g')
    rw [← map_add]; congr 1; unfold gtil; rw [map_add]; rfl)
  map_smul' r g := Subtype.ext (by
    change psiOf M U Z E i (gtil M U Z H₀ (r • g)) = r • psiOf M U Z E i (gtil M U Z H₀ g)
    rw [← map_smul]; congr 1; unfold gtil; rw [map_smul]; rfl)

theorem psiHom_val (i : ι) {n : ℤ} (g : H₀.module.grading n) :
    (psiHom M U Z H₀ E i n g).val = psiOf M U Z E i (gtil M U Z H₀ g) := rfl

/-- The inverse on a homogeneous piece. -/
def invPiece (n : ℤ) : H₀.module.grading n →ₗ[R] H.module.M ⊗[R] Z.M :=
  ∑ i, (TensorProduct.mk R H.module.M Z.M).flip (E.vec i) ∘ₗ
    (H.module.grading (n - E.deg i)).subtype ∘ₗ
      (H.homogeneousEquiv (n - E.deg i)).symm.toLinearMap ∘ₗ psiHom M U Z H₀ E i n

theorem invPiece_apply (n : ℤ) (g : H₀.module.grading n) :
    invPiece M U Z H H₀ E n g =
      ∑ i, ((H.homogeneousEquiv (n - E.deg i)).symm (psiHom M U Z H₀ E i n g) : H.module.M) ⊗ₜ[R]
        E.vec i := by
  simp [invPiece]

/-- The inverse Hom Künneth map. -/
def invH : H₀.module.M →ₗ[R] H.module.M ⊗[R] Z.M :=
  DirectSum.toModule R ℤ _ (fun n ↦ invPiece M U Z H H₀ E n) ∘ₗ
    (DirectSum.decomposeLinearEquiv H₀.module.grading).toLinearMap

theorem invH_of_mem {n : ℤ} {g : H₀.module.M} (hg : g ∈ H₀.module.grading n) :
    invH M U Z H H₀ E g = invPiece M U Z H H₀ E n ⟨g, hg⟩ := by
  have e1 : (DirectSum.decomposeLinearEquiv H₀.module.grading) g =
      DirectSum.lof R ℤ (fun i ↦ H₀.module.grading i) n ⟨g, hg⟩ := by
    rw [DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem H₀.module.grading hg]; rfl
  simp only [invH, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e1, DirectSum.toModule_lof]

theorem H_symm_congr {k k' : ℤ} (hk : k = k') (ψ : HomogeneousMap B (bimG M).rightModule U k)
    (ψ' : HomogeneousMap B (bimG M).rightModule U k') (h : ψ.val = ψ'.val) :
    ((H.homogeneousEquiv k).symm ψ : H.module.M) = (H.homogeneousEquiv k').symm ψ' := by
  subst hk
  rw [Subtype.ext h]

theorem gtil_fwdH {p q : ℤ} (h : H.module.grading p) (z : Z.grading q)
    (hg : fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1) ∈ H₀.module.grading (p + q)) (x : M.M ⊗[R] (regΔ W).M) :
    gtil M U Z H₀ (⟨_, hg⟩ : H₀.module.grading (p + q)) x =
      phiLin M U Z (H.homogeneousEquiv p h) z x :=
  evalH₀_fwdH M U Z H H₀ h z hg x

theorem psiOf_fwdH {p q : ℤ} (h : H.module.grading p) (z : Z.grading q) (i : ι)
    (hg : fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1) ∈ H₀.module.grading (p + q)) :
    psiOf M U Z E i (gtil M U Z H₀ (⟨_, hg⟩ : H₀.module.grading (p + q))) =
      E.coord i z.1 • (H.homogeneousEquiv p h).val := by
  refine LinearMap.ext fun m ↦ ?_
  induction m using DirectSum.Decomposition.inductionOn M.grading with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | @homogeneous a m =>
    rw [psiOf_apply M U Z E i _ m.2, gtil_fwdH M U Z H H₀ h z hg, phiLin_tmul M U Z _ z m.2, oneW,
      LinearEquiv.apply_symm_apply, MulOpposite.op_one, one_smul, map_zsmul, cI_tmul,
      LinearMap.smul_apply]
    by_cases hq : q = E.deg i
    · subst hq
      rw [smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
        Int.negOnePow_even _ ⟨E.deg i * a, rfl⟩, Units.val_one, one_smul]
    · simp only [E.coord_eq_zero i q z.1 z.2 hq, zero_smul, smul_zero]

theorem invH_fwdH_tmul {p q : ℤ} (h : H.module.grading p) (z : Z.grading q) :
    invH M U Z H H₀ E (fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1)) = h.1 ⊗ₜ[R] z.1 := by
  have hg : fwdH M U Z H H₀ (h.1 ⊗ₜ[R] z.1) ∈ H₀.module.grading (p + q) :=
    fwdH_mem M U Z H H₀ _ _ (dgExtTmul_mem H.module Z h.2 z.2)
  rw [invH_of_mem M U Z H H₀ E hg, invPiece_apply]
  have key : ∀ i, ((H.homogeneousEquiv (p + q - E.deg i)).symm
      (psiHom M U Z H₀ E i (p + q) ⟨_, hg⟩) : H.module.M) = E.coord i z.1 • h.1 := by
    intro i
    have hv := psiOf_fwdH M U Z H H₀ E h z i hg
    rw [← psiHom_val] at hv
    by_cases hq : q = E.deg i
    · subst hq
      rw [H_symm_congr M U H (show p + E.deg i - E.deg i = p by ring) _ (E.coord i z.1 • H.homogeneousEquiv p h)
        (by rw [hv]; rfl), map_smul, LinearEquiv.symm_apply_apply]
      rfl
    · rw [E.coord_eq_zero i q z.1 z.2 hq, zero_smul] at hv ⊢
      rw [show psiHom M U Z H₀ E i (p + q) ⟨_, hg⟩ = 0 from Subtype.ext hv, map_zero]
      rfl
  simp only [key, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, E.expand]

theorem rmulX_one_tmul (c : W.A) (u : U.M) (z : Z.M) :
    rmulX U Z (tens 1 c) (u ⊗ₜ[R] z) = u ⊗ₜ[R] (op c • z) := by
  induction z using DirectSum.Decomposition.inductionOn Z.grading with
  | zero => simp only [TensorProduct.tmul_zero, map_zero, smul_zero]
  | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz', smul_add]
  | @homogeneous q z =>
    rw [rmulX_tmul U Z ⟨1, SetLike.GradedOne.one_mem (A := B.grading)⟩ c u z.2, zero_mul,
      Int.negOnePow_zero, Units.val_one, one_smul, MulOpposite.op_one, one_smul]

theorem rmulX_one_expand (c : W.A) (y : U.M ⊗[R] Z.M) :
    rmulX U Z (tens 1 c) y = ∑ i, cI U Z E i y ⊗ₜ[R] (op c • E.vec i) := by
  induction y using TensorProduct.inductionOn with
  | add u v hu hv => simp only [map_add, hu, hv, TensorProduct.add_tmul, Finset.sum_add_distrib]
  | tmul u z =>
    rw [rmulX_one_tmul]
    simp only [cI_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum]
    congr 1
    conv_lhs => rw [← E.expand z]
    change rightMulLin Z c (∑ i, E.coord i z • E.vec i) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul (rightMulLin Z c) _ _

theorem fwdH_invH_of_mem {n : ℤ} {g : H₀.module.M} (hg : g ∈ H₀.module.grading n) :
    fwdH M U Z H H₀ (invH M U Z H H₀ E g) = g := by
  rw [invH_of_mem M U Z H H₀ E hg, invPiece_apply, map_sum]
  set hi := fun i ↦ (H.homogeneousEquiv (n - E.deg i)).symm (psiHom M U Z H₀ E i n ⟨g, hg⟩)
  have hmem : ∀ i, fwdH M U Z H H₀ ((hi i : H.module.M) ⊗ₜ[R] E.vec i) ∈
      H₀.module.grading (n - E.deg i + E.deg i) :=
    fun i ↦ fwdH_mem M U Z H H₀ _ _ (dgExtTmul_mem H.module Z (hi i).2 (E.vec_mem i))
  have hmem' : ∀ i, fwdH M U Z H H₀ ((hi i : H.module.M) ⊗ₜ[R] E.vec i) ∈ H₀.module.grading n :=
    fun i ↦ by simpa only [sub_add_cancel] using hmem i
  have hS : ∑ i, fwdH M U Z H H₀ ((hi i : H.module.M) ⊗ₜ[R] E.vec i) ∈ H₀.module.grading n :=
    Submodule.sum_mem _ fun i _ ↦ hmem' i
  refine H₀_eq M U Z H₀ hS hg fun a l m hm w hw ↦ ?_
  have e1 : (⟨_, hS⟩ : H₀.module.grading n) = ∑ i, ⟨_, hmem' i⟩ :=
    Subtype.ext (by rw [Submodule.coe_sum])
  rw [e1, map_sum, Submodule.coe_sum]
  erw [LinearMap.sum_apply]
  have e2 : ∀ i, (H₀.homogeneousEquiv n ⟨_, hmem' i⟩).val (m ⊗ₜ[R] w) =
      cI U Z E i (gtil M U Z H₀ ⟨g, hg⟩ (m ⊗ₜ[R] oneW W)) ⊗ₜ[R]
        (op (regToTensorEquiv W w) • E.vec i) := by
    intro i
    rw [evalH₀_congr M U Z H₀ (show n = n - E.deg i + E.deg i by ring) _ (hmem i),
      evalH₀_fwdH M U Z H H₀ (hi i) ⟨_, E.vec_mem i⟩ (hmem i), phiLin_tmul M U Z _ _ hm]
    simp only [hi, LinearEquiv.apply_symm_apply]
    rw [show (psiHom M U Z H₀ E i n ⟨g, hg⟩).val m = psiOf M U Z E i (gtil M U Z H₀ ⟨g, hg⟩) m
      from rfl, psiOf_apply M U Z E i _ hm, ← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul',
      Int.cast_smul_eq_zsmul, smul_smul, ← Units.val_mul, ← Int.negOnePow_add,
      Int.negOnePow_even _ ⟨E.deg i * a, rfl⟩, Units.val_one, one_smul]
  rw [Finset.sum_congr rfl fun i _ ↦ e2 i]
  have e3 : m ⊗ₜ[R] w = rmulK M (regΔ W) (tens 1 (regToTensorEquiv W w)) (m ⊗ₜ[R] oneW W) := by
    rw [rmulK_tmul M (regΔ W) ⟨1, SetLike.GradedOne.one_mem (A := B.grading)⟩ _ m (oneW_mem W),
      rmulG_one, rmulG_regΔ, oneW, LinearEquiv.apply_symm_apply, one_mul,
      LinearEquiv.symm_apply_apply, zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
  change _ = gtil M U Z H₀ ⟨g, hg⟩ (m ⊗ₜ[R] w)
  rw [e3, gtil_right, rmulX_one_expand U Z E]
  rfl

theorem fwdH_invH (g : H₀.module.M) : fwdH M U Z H H₀ (invH M U Z H H₀ E g) = g := by
  induction g using DirectSum.Decomposition.inductionOn H₀.module.grading with
  | zero => simp only [map_zero]
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | @homogeneous n g => exact fwdH_invH_of_mem M U Z H H₀ E g.2

theorem invH_fwdH (x : H.module.M ⊗[R] Z.M) : invH M U Z H H₀ E (fwdH M U Z H H₀ x) = x := by
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, map_add, hu, hv]
  | tmul h z =>
    induction h using DirectSum.Decomposition.inductionOn H.module.grading with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | @homogeneous p h =>
      induction z using DirectSum.Decomposition.inductionOn Z.grading with
      | zero => simp only [TensorProduct.tmul_zero, map_zero]
      | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
      | @homogeneous q z => exact invH_fwdH_tmul M U Z H H₀ E h z

/-- **Strict Hom Künneth.** For a kernel `M` over `B`, any `W`-module `Z` with a finite
homogeneous basis, and Hom presentations `H` of `Hom_B(M, U)` and `H₀` of
`Hom_{B ⊗ W}(M ⊠ W, U ⊠ Z)`, the forward map is an isomorphism of DG modules. -/
def homKunnethIso : dgExtModule H.module Z ≅ H₀.module :=
  dgModIsoOfBijective (homKunnethFwd M U Z H H₀)
    ⟨Function.LeftInverse.injective (g := invH M U Z H H₀ E) (invH_fwdH M U Z H H₀ E),
      Function.RightInverse.surjective (g := invH M U Z H H₀ E) (fwdH_invH M U Z H H₀ E)⟩

end Inv

section BasisExists

variable {W : DifferentialGradedAlgebra.{0, 0} R} (Z : DifferentialGradedModule.{0, 0, 0} W)

/-- The projection onto the degree `q` component. -/
def projq (q : ℤ) : Z.M →ₗ[R] Z.M :=
  (Z.grading q).subtype ∘ₗ DirectSum.component R ℤ (fun i ↦ Z.grading i) q ∘ₗ
    (DirectSum.decomposeLinearEquiv Z.grading).toLinearMap

theorem projq_apply (q : ℤ) (x : Z.M) :
    projq Z q x = (DirectSum.decompose Z.grading x q : Z.M) := rfl

theorem projq_mem (q : ℤ) (x : Z.M) : projq Z q x ∈ Z.grading q := (DirectSum.decompose Z.grading x q).2

theorem projq_of_mem {q q' : ℤ} {x : Z.M} (hx : x ∈ Z.grading q') (h : q' ≠ q) : projq Z q x = 0 := by
  rw [projq_apply, DirectSum.decompose_of_mem_ne Z.grading hx h]

theorem projq_self {q : ℤ} {x : Z.M} (hx : x ∈ Z.grading q) : projq Z q x = x := by
  rw [projq_apply, DirectSum.decompose_of_mem_same Z.grading hx]

theorem sum_projq (lo hi : ℤ) (hb : ∀ q, q < lo ∨ hi < q → Z.grading q = ⊥) (x : Z.M) :
    ∑ q ∈ Finset.Icc lo hi, projq Z q x = x := by
  classical
  conv_rhs => rw [← DirectSum.sum_support_decompose Z.grading x]
  symm
  refine Finset.sum_subset (fun q hq ↦ ?_) (fun q _ hq ↦ ?_)
  · rw [Finset.mem_Icc]
    by_contra hc
    have h0 : Z.grading q = ⊥ := hb q (by omega)
    have : DirectSum.decompose Z.grading x q = 0 :=
      Subtype.ext ((Submodule.eq_bot_iff _).mp h0 _ (DirectSum.decompose Z.grading x q).2)
    exact (DFinsupp.mem_support_iff.mp hq) this
  · rw [DFinsupp.notMem_support_iff.mp hq]; rfl

/-- A finitely generated projective DG module with bounded grading has a finite homogeneous
dual basis. -/
theorem exists_homogBasis [Module.Projective R Z.M] [Module.Finite R Z.M] (lo hi : ℤ)
    (hb : ∀ q, q < lo ∨ hi < q → Z.grading q = ⊥) :
    ∃ (ι : Type) (_ : Fintype ι), Nonempty (HomogBasis Z ι) := by
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R Z.M
  refine ⟨Finset.Icc lo hi × Fin n, inferInstance, ⟨{
    deg := fun k ↦ k.1.1
    vec := fun k ↦ projq Z k.1.1 (f (Pi.single k.2 1))
    vec_mem := fun k ↦ projq_mem Z _ _
    coord := fun k ↦ LinearMap.proj k.2 ∘ₗ g ∘ₗ projq Z k.1.1
    coord_eq_zero := fun k q z hz hq ↦ by
      simp only [LinearMap.comp_apply, projq_of_mem Z hz hq, map_zero]
    expand := fun z ↦ ?_ }⟩⟩
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [← sum_projq Z lo hi hb z]
  rw [← Finset.sum_coe_sort (Finset.Icc lo hi)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have e : projq Z q.1 z = f (g (projq Z q.1 z)) := by
    rw [← LinearMap.comp_apply f g, hfg, LinearMap.id_apply]
  have hs : g (projq Z q.1 z) = ∑ i, g (projq Z q.1 z) i • Pi.single i 1 :=
    (Finset.univ_sum_single _).symm.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [← Pi.single_smul', smul_eq_mul, mul_one])
  have h2 : projq Z q.1 (f (g (projq Z q.1 z))) =
      ∑ i, g (projq Z q.1 z) i • projq Z q.1 (f (Pi.single i 1)) := by
    conv_lhs => rw [hs]
    simp only [map_sum, map_smul]
  calc _ = ∑ i, g (projq Z q.1 z) i • projq Z q.1 (f (Pi.single i 1)) := rfl
    _ = projq Z q.1 (f (g (projq Z q.1 z))) := h2.symm
    _ = projq Z q.1 (projq Z q.1 z) := by rw [← e]
    _ = projq Z q.1 z := projq_self Z (projq_mem Z q.1 z)

end BasisExists

end IntegralARC.Kernel
