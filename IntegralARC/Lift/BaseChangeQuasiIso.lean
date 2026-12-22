module

public import IntegralARC.Lift.CellBaseChange
public import IntegralARC.Lift.TensorBaseChange
public import IntegralARC.Lift.FieldFiberConservativity
public import StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryProducts
public import IntegralARC.Lift.BaseChangeHomotopy

/-! # Base change of quasi-isomorphisms between torsion-free modules

A quasi-isomorphism of DG modules over a DG `ℤ`-algebra whose underlying groups are torsion-free
stays a quasi-isomorphism after base change to `ZMod p` and to `ℚ`. The proof is elementwise:
the mapping cone is acyclic, and a cycle modulo `p` lifts to a cycle up to `p` times a boundary. -/

@[expose] public noncomputable section

namespace IntegralARC.Lift

open CategoryTheory DifferentialGraded DifferentialGradedModule IntegralARC.Line
open scoped TensorProduct DirectSum

variable {B : DifferentialGradedAlgebra.{0, 0} ℤ}

/-- No nonzero element is killed by a positive integer. -/
def TorsionFreeDG (M : DifferentialGradedModule.{0, 0, 0} B) : Prop :=
  ∀ (m : ℕ) (x : M.M), 0 < m → m • x = 0 → x = 0

section Homogeneous

variable {M : DifferentialGradedModule.{0, 0, 0} B}

theorem mem_grading_of_nsmul_mem (hM : TorsionFreeDG M) {m : ℕ} (hm : 0 < m) {x : M.M} {n : ℤ}
    (h : m • x ∈ M.grading n) : x ∈ M.grading n := by
  classical
  let y : M.M := (DirectSum.decompose M.grading x n : M.M)
  have hy : y ∈ M.grading n := (DirectSum.decompose M.grading x n).2
  have h0 : DirectSum.decompose M.grading (m • x) = m • DirectSum.decompose M.grading x :=
    map_nsmul (DirectSum.decomposeAddEquiv M.grading) m x
  have h1 : (DirectSum.decompose M.grading (m • x) n : M.M) = m • y := by
    rw [h0]
    rfl
  have h2 : (DirectSum.decompose M.grading (m • x) n : M.M) = m • x :=
    DirectSum.decompose_of_mem_same M.grading h
  have h3 : m • (x - y) = 0 := by rw [smul_sub, ← h1, h2, sub_self]
  rw [sub_eq_zero.mp (hM m _ hm h3)]
  exact hy

end Homogeneous

section Cone

variable {V Y : DifferentialGradedModule.{0, 0, 0} B} (f : V ⟶ Y)

theorem f_d (x : V.M) : f.toFun (V.d x) = Y.d (f.toFun x) :=
  congrArg (fun g ↦ g x) f.map_d

/-- **The mapping cone of a quasi-isomorphism is acyclic.** -/
theorem cone_exact (hf : IsQuasiIsomorphism f) (m : ℤ) {v : V.M} {y : Y.M}
    (hv : v ∈ V.grading (m + 1)) (hy : y ∈ Y.grading m) (hdv : V.d v = 0)
    (hfv : f.toFun v = Y.d y) :
    ∃ a : V.M, a ∈ V.grading m ∧ ∃ b : Y.M, b ∈ Y.grading (m - 1) ∧
      V.d a = v ∧ f.toFun a = y + Y.d b := by
  have hy' : y ∈ Y.grading (m + 1 - 1) := by rw [add_sub_cancel_right]; exact hy
  obtain ⟨w, hw, hdw⟩ := (hf (m + 1)).2 v hv hdv ⟨y, hy', hfv.symm⟩
  have hw' : w ∈ V.grading m := by rw [add_sub_cancel_right] at hw; exact hw
  have hc : Y.d (y - f.toFun w) = 0 := by
    rw [map_sub, ← f_d, hdw, hfv, sub_self]
  obtain ⟨x, hx, hdx, z, hz, hdz⟩ :=
    (hf m).1 (y - f.toFun w) (sub_mem hy (f.map_grading m w hw')) hc
  refine ⟨w + x, add_mem hw' hx, -z, neg_mem hz, by rw [map_add, hdw, hdx, add_zero], ?_⟩
  rw [map_add, map_neg, hdz]
  abel

end Cone

section ZModBC

variable (p : ℕ) [Fact p.Prime]

theorem exists_one_tmul_zmod {X : Type} [AddCommGroup X] (t : ZMod p ⊗[ℤ] X) :
    ∃ x : X, t = (1 : ZMod p) ⊗ₜ[ℤ] x := by
  induction t using TensorProduct.inductionOn with
  | tmul r x =>
    refine ⟨(r.val : ℤ) • x, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨x₁, rfl⟩ := h₁
    obtain ⟨x₂, rfl⟩ := h₂
    exact ⟨x₁ + x₂, (TensorProduct.tmul_add _ _ _).symm⟩

variable {M : DifferentialGradedModule.{0, 0, 0} B}

theorem exists_incBC_zmod {n : ℤ} {y : (Line.baseChangeDGMod (ZMod p) M).M}
    (hy : y ∈ (Line.baseChangeDGMod (ZMod p) M).grading n) :
    ∃ y₀ : M.M, y₀ ∈ M.grading n ∧ y = incBC (ZMod p) M y₀ := by
  obtain ⟨t, rfl⟩ := hy
  obtain ⟨x, rfl⟩ := exists_one_tmul_zmod p t
  exact ⟨x.val.val, x.val.property, rfl⟩

theorem incBC_eq_zero_zmod {m : M.M} (h : incBC (ZMod p) M m = 0) : ∃ m' : M.M, p • m' = m := by
  have h1 : ((1 : ZMod p) ⊗ₜ[ℤ] (⟨m⟩ : AsAb M.M) : ZMod p ⊗[ℤ] AsAb M.M) = 0 :=
    congrArg BaseDGModCarrier.val h
  have h2 : ((⟨m⟩ : AsAb M.M) ⊗ₜ[ℤ] (1 : ZMod p) : AsAb M.M ⊗[ℤ] ZMod p) = 0 := by
    have := congrArg (TensorProduct.comm ℤ (ZMod p) (AsAb M.M)) h1
    simpa using this
  obtain ⟨y, hy⟩ := mem_range_nsmul_of_tmul_zmod_eq_zero p _ h2
  exact ⟨y.val, congrArg AsAb.val hy⟩

theorem incBC_nsmul_p (m : M.M) : incBC (ZMod p) M (p • m) = 0 := by
  rw [map_nsmul, incBC_apply]
  apply BaseDGModCarrier.ext
  change p • ((1 : ZMod p) ⊗ₜ[ℤ] (⟨m⟩ : AsAb M.M)) = 0
  rw [← Nat.cast_smul_eq_nsmul ℤ, TensorProduct.smul_tmul', zsmul_eq_mul, mul_one,
    Int.cast_natCast, ZMod.natCast_self, TensorProduct.zero_tmul]

end ZModBC

theorem baseChangeDGModMap_incBC (k : Type) [CommRing k] {V Y : DifferentialGradedModule.{0, 0, 0} B}
    (f : V ⟶ Y) (x : V.M) :
    (baseChangeDGModMap k f).toFun (incBC k V x) = incBC k Y (f.toFun x) :=
  baseChangeDGModMap_tmul k f 1 x

section ZModQuasiIso

variable (p : ℕ) [Fact p.Prime] {V Y : DifferentialGradedModule.{0, 0, 0} B} (f : V ⟶ Y)

/-- **Base change to `ZMod p` keeps quasi-isomorphisms between torsion-free modules.** -/
theorem isQuasiIsomorphism_baseChange_zmod (hf : IsQuasiIsomorphism f) (hV : TorsionFreeDG V)
    (hY : TorsionFreeDG Y) : IsQuasiIsomorphism (baseChangeDGModMap (ZMod p) f) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have dd : ∀ {M : DifferentialGradedModule.{0, 0, 0} B} (x : M.M), M.d (M.d x) = 0 :=
    fun {M} x ↦ congrArg (fun g ↦ g x) M.d_comp_d
  intro n
  constructor
  · intro y hy hdy
    obtain ⟨y₀, hy₀, rfl⟩ := exists_incBC_zmod p hy
    rw [incBC_d] at hdy
    obtain ⟨y₁, hy₁⟩ := incBC_eq_zero_zmod p hdy
    have hy₁m : y₁ ∈ Y.grading (n + 1) :=
      mem_grading_of_nsmul_mem hY hp (hy₁ ▸ Y.d_mem n y₀ hy₀)
    have hdy₁ : Y.d y₁ = 0 := hY p _ hp (by rw [← map_nsmul, hy₁, dd])
    obtain ⟨a, ha, b, hb, hda, hfa⟩ := cone_exact f hf (n + 1) (v := 0) (y := y₁)
      (zero_mem _) hy₁m (map_zero _) (by rw [map_zero, hdy₁])
    have hb' : b ∈ Y.grading n := by rw [add_sub_cancel_right] at hb; exact hb
    obtain ⟨a', ha', b', hb', hda', hfa'⟩ := cone_exact f hf n (v := p • a) (y := y₀ + p • b)
      (nsmul_mem ha _) (add_mem hy₀ (nsmul_mem hb' _)) (by rw [map_nsmul, hda, smul_zero])
      (by rw [map_nsmul, hfa, map_add, map_nsmul, smul_add, hy₁])
    refine ⟨incBC (ZMod p) V a', incBC_mem _ V ha', ?_, incBC (ZMod p) Y (-b'),
      incBC_mem _ Y (neg_mem hb'), ?_⟩
    · rw [incBC_d, hda', incBC_nsmul_p]
    · rw [incBC_d, baseChangeDGModMap_incBC, hfa', ← map_sub,
        show y₀ - (y₀ + p • b + Y.d b') = Y.d (-b') - p • b by rw [map_neg]; abel,
        map_sub, incBC_nsmul_p, sub_zero]
  · intro x hx hdx ⟨z, hz, hdz⟩
    obtain ⟨x₀, hx₀, rfl⟩ := exists_incBC_zmod p hx
    obtain ⟨z₀, hz₀, rfl⟩ := exists_incBC_zmod p hz
    rw [incBC_d] at hdx
    rw [incBC_d, baseChangeDGModMap_incBC] at hdz
    obtain ⟨x₁, hx₁⟩ := incBC_eq_zero_zmod p hdx
    have hx₁m : x₁ ∈ V.grading (n + 1) :=
      mem_grading_of_nsmul_mem hV hp (hx₁ ▸ V.d_mem n x₀ hx₀)
    have hdx₁ : V.d x₁ = 0 := hV p _ hp (by rw [← map_nsmul, hx₁, dd])
    have hw0 : incBC (ZMod p) Y (f.toFun x₀ - Y.d z₀) = 0 := by rw [map_sub, hdz, sub_self]
    obtain ⟨w, hw⟩ := incBC_eq_zero_zmod p hw0
    have hfx₀ : f.toFun x₀ ∈ Y.grading n := f.map_grading n x₀ hx₀
    have hdz₀ : Y.d z₀ ∈ Y.grading n := by
      have := Y.d_mem (n - 1) z₀ hz₀
      rwa [sub_add_cancel] at this
    have hwm : w ∈ Y.grading n := mem_grading_of_nsmul_mem hY hp (hw ▸ sub_mem hfx₀ hdz₀)
    have hfx₁ : f.toFun x₁ = Y.d w := by
      have h1 : p • (f.toFun x₁ - Y.d w) = 0 := by
        rw [smul_sub, ← map_nsmul, ← map_nsmul, hx₁, hw, f_d, map_sub, dd, sub_zero, sub_self]
      exact sub_eq_zero.mp (hY p _ hp h1)
    obtain ⟨a, ha, b, hb, hda, hfa⟩ := cone_exact f hf n hx₁m hwm hdx₁ hfx₁
    have hv : x₀ - p • a ∈ V.grading (n - 1 + 1) := by
      rw [sub_add_cancel]; exact sub_mem hx₀ (nsmul_mem ha _)
    obtain ⟨a'', hmem, -, -, hda'', -⟩ := cone_exact f hf (n - 1) (v := x₀ - p • a)
      (y := z₀ - p • b) hv (sub_mem hz₀ (nsmul_mem hb _))
      (by rw [map_sub, map_nsmul, hda, hx₁, sub_self])
      (by
        rw [map_sub, map_nsmul, hfa, smul_add, hw, map_sub, map_nsmul]
        abel)
    exact ⟨incBC (ZMod p) V a'', incBC_mem _ V hmem, by
      rw [incBC_d, hda'', map_sub, incBC_nsmul_p, sub_zero]⟩

end ZModQuasiIso

section RatQuasiIso

theorem exists_inv_tmul_rat {X : Type} [AddCommGroup X] (t : ℚ ⊗[ℤ] X) :
    ∃ N : ℕ, 0 < N ∧ ∃ x : X, t = ((N : ℚ)⁻¹) ⊗ₜ[ℤ] x := by
  induction t using TensorProduct.inductionOn with
  | tmul q x =>
    refine ⟨q.den, q.den_pos, q.num • x, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul, ← div_eq_mul_inv,
      Rat.num_div_den]
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨N₁, hN₁, x₁, rfl⟩ := h₁
    obtain ⟨N₂, hN₂, x₂, rfl⟩ := h₂
    refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, (N₂ : ℤ) • x₁ + (N₁ : ℤ) • x₂, ?_⟩
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', zsmul_eq_mul, zsmul_eq_mul]
    have h1 : (N₁ : ℚ) ≠ 0 := by exact_mod_cast hN₁.ne'
    have h2 : (N₂ : ℚ) ≠ 0 := by exact_mod_cast hN₂.ne'
    congr 2 <;> push_cast <;> field_simp

variable {M : DifferentialGradedModule.{0, 0, 0} B}

theorem exists_incBC_rat {n : ℤ} {y : (Line.baseChangeDGMod ℚ M).M}
    (hy : y ∈ (Line.baseChangeDGMod ℚ M).grading n) :
    ∃ N : ℕ, 0 < N ∧ ∃ y₀ : M.M, y₀ ∈ M.grading n ∧ y = ((N : ℚ)⁻¹) • incBC ℚ M y₀ := by
  obtain ⟨t, rfl⟩ := hy
  obtain ⟨N, hN, x, rfl⟩ := exists_inv_tmul_rat t
  exact ⟨N, hN, x.val.val, x.val.property, tmul_eq_smul_incBC ℚ M _ _⟩

theorem incBC_eq_zero_rat {m : M.M} (h : incBC ℚ M m = 0) : ∃ k : ℕ, 0 < k ∧ k • m = 0 := by
  have h1 : ((1 : ℚ) ⊗ₜ[ℤ] (⟨m⟩ : AsAb M.M) : ℚ ⊗[ℤ] AsAb M.M) = 0 :=
    congrArg BaseDGModCarrier.val h
  have h2 : ((⟨m⟩ : AsAb M.M) ⊗ₜ[ℤ] (1 : ℚ) : AsAb M.M ⊗[ℤ] ℚ) = 0 := by
    have := congrArg (TensorProduct.comm ℤ ℚ (AsAb M.M)) h1
    simpa using this
  obtain ⟨k, hk, hkm⟩ := exists_pos_nsmul_eq_zero_of_tmul_rat_eq_zero _ h2
  exact ⟨k, hk, congrArg AsAb.val hkm⟩

theorem eq_zero_of_incBC_rat (hM : TorsionFreeDG M) {m : M.M} (h : incBC ℚ M m = 0) : m = 0 := by
  obtain ⟨k, hk, hkm⟩ := incBC_eq_zero_rat h
  exact hM k m hk hkm

variable {V Y : DifferentialGradedModule.{0, 0, 0} B} (f : V ⟶ Y)

theorem incBC_rat_nsmul (m : ℕ) (x : M.M) :
    incBC ℚ M (m • x) = (m : ℚ) • incBC ℚ M x := by
  rw [map_nsmul, Nat.cast_smul_eq_nsmul]

/-- **Base change to `ℚ` keeps quasi-isomorphisms between torsion-free modules.** -/
theorem isQuasiIsomorphism_baseChange_rat (hf : IsQuasiIsomorphism f) (hV : TorsionFreeDG V)
    (hY : TorsionFreeDG Y) : IsQuasiIsomorphism (baseChangeDGModMap ℚ f) := by
  have fs : ∀ (r : ℚ) (x : (Line.baseChangeDGMod ℚ V).M),
      (baseChangeDGModMap ℚ f).toFun (r • x) = r • (baseChangeDGModMap ℚ f).toFun x :=
    fun r x ↦ map_smul _ r x
  have ds : ∀ {X : DifferentialGradedModule.{0, 0, 0} B} (r : ℚ) (x : (Line.baseChangeDGMod ℚ X).M),
      (Line.baseChangeDGMod ℚ X).d (r • x) = r • (Line.baseChangeDGMod ℚ X).d x :=
    fun r x ↦ map_smul _ r x
  intro n
  constructor
  · intro y hy hdy
    obtain ⟨N, hN, y₀, hy₀, rfl⟩ := exists_incBC_rat hy
    have hN' : ((N : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast hN.ne')
    rw [ds, incBC_d, smul_eq_zero] at hdy
    have hdy₀ : Y.d y₀ = 0 := eq_zero_of_incBC_rat hY (hdy.resolve_left hN')
    obtain ⟨x₀, hx₀, hdx₀, z₀, hz₀, hdz₀⟩ := (hf n).1 y₀ hy₀ hdy₀
    refine ⟨((N : ℚ)⁻¹) • incBC ℚ V x₀, Submodule.smul_mem _ _ (incBC_mem _ V hx₀), ?_,
      ((N : ℚ)⁻¹) • incBC ℚ Y z₀, Submodule.smul_mem _ _ (incBC_mem _ Y hz₀), ?_⟩
    · rw [ds, incBC_d, hdx₀, map_zero, smul_zero]
    · rw [ds, incBC_d, hdz₀, fs, baseChangeDGModMap_incBC, map_sub, smul_sub]
  · intro x hx hdx ⟨z, hz, hdz⟩
    obtain ⟨N, hN, x₀, hx₀, rfl⟩ := exists_incBC_rat hx
    obtain ⟨K, hK, z₀, hz₀, rfl⟩ := exists_incBC_rat hz
    have hN' : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
    have hK' : (K : ℚ) ≠ 0 := by exact_mod_cast hK.ne'
    rw [ds, incBC_d, smul_eq_zero] at hdx
    have hdx₀ : V.d x₀ = 0 := eq_zero_of_incBC_rat hV (hdx.resolve_left (inv_ne_zero hN'))
    rw [ds, incBC_d, fs, baseChangeDGModMap_incBC] at hdz
    have h1 : incBC ℚ Y (N • Y.d z₀ - K • f.toFun x₀) = 0 := by
      rw [map_sub, incBC_rat_nsmul, incBC_rat_nsmul]
      have := congrArg (fun u ↦ ((N : ℚ) * K) • u) hdz
      simp only [smul_smul] at this
      rw [show (N : ℚ) * K * (K : ℚ)⁻¹ = N by field_simp,
        show (N : ℚ) * K * (N : ℚ)⁻¹ = K by field_simp] at this
      rw [this, sub_self]
    have h2 : f.toFun (K • x₀) = Y.d (N • z₀) := by
      rw [map_nsmul, map_nsmul]
      exact (sub_eq_zero.mp (eq_zero_of_incBC_rat hY h1)).symm
    obtain ⟨w, hw, hdw⟩ := (hf n).2 (K • x₀) (nsmul_mem hx₀ _)
      (by rw [map_nsmul, hdx₀, smul_zero]) ⟨N • z₀, nsmul_mem hz₀ _, h2.symm⟩
    refine ⟨((N : ℚ) * K)⁻¹ • incBC ℚ V w, Submodule.smul_mem _ _ (incBC_mem _ V hw), ?_⟩
    rw [ds, incBC_d, hdw, incBC_rat_nsmul, smul_smul]
    congr 1
    field_simp

end RatQuasiIso

section Derived

/-- Base change to `k` keeps quasi-isomorphisms between torsion-free modules. -/
def BCQuasi (k : Type) [CommRing k] (B : DifferentialGradedAlgebra.{0, 0} ℤ) : Prop :=
  ∀ ⦃V Y : DifferentialGradedModule.{0, 0, 0} B⦄ (g : V ⟶ Y), IsQuasiIsomorphism g →
    TorsionFreeDG V → TorsionFreeDG Y → IsQuasiIsomorphism (baseChangeDGModMap k g)

theorem bcQuasi_zmod (p : ℕ) [Fact p.Prime] : BCQuasi (ZMod p) B :=
  fun _ _ g hg hV hY ↦ isQuasiIsomorphism_baseChange_zmod p g hg hV hY

theorem bcQuasi_rat : BCQuasi ℚ B :=
  fun _ _ g hg hV hY ↦ isQuasiIsomorphism_baseChange_rat g hg hV hY

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- **A derived isomorphism from a homotopically projective module to a torsion-free module
survives scalar extension.** -/
def bcDerivedIso (k : Type) [CommRing k] (hk : BCQuasi k B)
    {V Y : DifferentialGradedModule.{0, 0, 0} B}
    (hV : (acyclic' B).leftOrthogonal ((toHomotopyCategory B).obj V))
    (tV : TorsionFreeDG V) (tY : TorsionFreeDG Y)
    (e : (toDerivedCategory' B).obj V ≅ (toDerivedCategory' B).obj Y) :
    (toDerivedCategory' (Line.baseChangeDGA k B)).obj (Line.baseChangeDGMod k V) ≅
      (toDerivedCategory' (Line.baseChangeDGA k B)).obj (Line.baseChangeDGMod k Y) :=
  let Q := (quasiIsomorphisms' B).Q
  let H := toHomotopyCategory B
  let f := (Equiv.ofBijective (Q.map : (H.obj V ⟶ H.obj Y) → _)
    (bijective_q_map_of_leftOrthogonal hV _)).symm e.hom
  have hf : Q.map f = e.hom :=
    (Equiv.ofBijective _ (bijective_q_map_of_leftOrthogonal hV _)).apply_symm_apply _
  let g : V ⟶ Y := (H.map_surjective f).choose
  have hg : H.map g = f := (H.map_surjective f).choose_spec
  have hiso : IsIso (Q.map (H.map g)) := by rw [hg, hf]; infer_instance
  have hq : IsQuasiIsomorphism g :=
    isQuasiIsomorphism_of_quasiIso g ((isIso_q_map_toHomotopyCategory_map_iff _ g).mp hiso)
  have hqk := quasiIso_of_isQuasiIsomorphism _ (hk g hq tV tY)
  have : IsIso ((quasiIsomorphisms' (Line.baseChangeDGA k B)).Q.map
      ((toHomotopyCategory (Line.baseChangeDGA k B)).map (baseChangeDGModMap k g))) :=
    (isIso_q_map_toHomotopyCategory_map_iff _ _).mpr hqk
  asIso ((quasiIsomorphisms' (Line.baseChangeDGA k B)).Q.map
      ((toHomotopyCategory (Line.baseChangeDGA k B)).map (baseChangeDGModMap k g)))

end Derived

end IntegralARC.Lift
