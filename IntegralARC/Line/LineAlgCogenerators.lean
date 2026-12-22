module

public import IntegralARC.Line.LineAlgModules
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Acyclic Injective Cogenerators of the Finite-Line Algebra (Claim 115 §2, Facts 2–3)

For a nonpositive differential graded algebra `T` supported in `[-d, 0]` over a field `k`,
let `Γ := LineAlg T d`. This file constructs the `d` injective left `Γ`-modules

  `rowDual i := Hom_k(e_i Γ, k)` (`i : Fin d`, corresponding to layers `0, -1, …, -(d - 1)`)

and proves:
1. `rowDual_injective`: each `rowDual i` is an injective object of `ModuleCat Γ`.
2. `exists_contracting_homotopy_rowDual`: each `toDG (rowDual i)` admits an explicit degree-`-1`
   contracting homotopy (dual to an explicit right contracting homotopy `hR` on `e_i Γ`), hence
   is acyclic (`isAcyclicMod_rowDual`).
3. `exists_acyclic_injective_embedding`: every finite-dimensional acyclic `Γ`-module `M` embeds
   into a finite product `I` of copies of `rowDual i` (`i : Fin d`) such that `I` is injective,
   finite-dimensional, and acyclic, and the quotient `I / M` is also finite-dimensional and
   acyclic.
4. `ext_subsingleton_acyclic_of_ext_one`: if `Ext¹_Γ(X, Z) = 0` for all finite-dimensional
   acyclic `Γ`-modules `Z`, then `Ext^{n+1}_Γ(X, Z) = 0` for all `n : ℕ` and all
   finite-dimensional acyclic `Z`.
-/

@[expose] public section

namespace IntegralARC.Line

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace LineAlg

section RowHomotopy

universe u

variable {R : Type u} [CommRing R] {T : DifferentialGradedAlgebra R} {d : ℕ}
variable [IsSupportedIn T d]

/-- The `i`-th row `e_{i.castSucc} Γ` (`i : Fin d`) as an `R`-submodule of `LineAlg T d`. -/
def rowSubmodule (T : DifferentialGradedAlgebra R) (d : ℕ) [IsSupportedIn T d] (i : Fin d) :
    Submodule R (LineAlg T d) where
  carrier := { x | idem (T := T) (d := d) i.castSucc * x = x }
  add_mem' {x y} hx hy := by
    show idem i.castSucc * (x + y) = x + y
    rw [mul_add, hx, hy]
  zero_mem' := mul_zero _
  smul_mem' r {x} hx := by
    show idem i.castSucc * (r • x) = r • x
    rw [mul_smul_comm, hx]

/-- Right multiplication on `rowSubmodule T d i` by an element of `LineAlg T d`. -/
def rowMulRight (i : Fin d) (x : rowSubmodule T d i) (a : LineAlg T d) : rowSubmodule T d i :=
  ⟨x.1 * a, by
    change idem i.castSucc * (x.1 * a) = x.1 * a
    rw [← mul_assoc, x.2]⟩

lemma rowSubmodule_pVal_last_eq_zero {i : Fin d} (x : rowSubmodule T d i) :
    x.1.pVal i.castSucc (Fin.last d) = 0 := by
  have hpos : (0 : ℤ) < ((Fin.last d).val : ℤ) - (i.castSucc.val : ℤ) := by
    have := i.isLt
    simp only [Fin.val_last, Fin.val_castSucc]
    omega
  exact IsSupportedIn.eq_zero_of_pos (d := d) hpos (x.1.pure i.castSucc (Fin.last d)).2

lemma rowSubmodule_d_qVal_last_eq_zero {i : Fin d} (x : rowSubmodule T d i) (l : Fin d)
    (hl : l.val + 1 = d) : T.d (x.1.qVal i l) = 0 := by
  have hmem := T.d_mem ((l.val : ℤ) - (i.val : ℤ)) _ (x.1.diff i l).2
  have hpos : (0 : ℤ) < ((l.val : ℤ) - (i.val : ℤ)) + 1 := by
    have := i.isLt
    omega
  exact IsSupportedIn.eq_zero_of_pos (d := d) hpos hmem

/-- Underlying raw map of the explicit right contracting homotopy on `e_{i.castSucc} Γ`:
it places `x.qVal i l` in `pure i.castSucc l.castSucc` and `0` everywhere else. -/
def rowHomotopyRaw (i : Fin d) (x : LineAlg T d) : LineAlg T d where
  pure r s :=
    if hrs : r = i.castSucc ∧ s.val < d then
      ⟨x.qVal i ⟨s.val, hrs.2⟩, by
        rcases hrs with ⟨rfl, hs⟩
        exact (x.diff i ⟨s.val, hs⟩).2⟩
    else 0
  diff _ _ := 0

lemma rowHomotopyRaw_pVal (i : Fin d) (x : LineAlg T d) (r s : Fin (d + 1)) :
    (rowHomotopyRaw i x).pVal r s =
      if hrs : r = i.castSucc ∧ s.val < d then x.qVal i ⟨s.val, hrs.2⟩ else 0 := by
  simp only [rowHomotopyRaw, pVal]
  split_ifs <;> rfl

lemma rowHomotopyRaw_pVal_castSucc (i : Fin d) (x : LineAlg T d) (r : Fin (d + 1)) (l : Fin d) :
    (rowHomotopyRaw i x).pVal r l.castSucc = if r = i.castSucc then x.qVal i l else 0 := by
  rw [rowHomotopyRaw_pVal]
  by_cases hr : r = i.castSucc
  · have h : r = i.castSucc ∧ l.castSucc.val < d := ⟨hr, l.isLt⟩
    rw [dif_pos h, if_pos hr]
    rfl
  · have h : ¬(r = i.castSucc ∧ l.castSucc.val < d) := fun hc ↦ hr hc.1
    rw [dif_neg h, if_neg hr]

lemma rowHomotopyRaw_pVal_last (i : Fin d) (x : LineAlg T d) (r : Fin (d + 1)) :
    (rowHomotopyRaw i x).pVal r (Fin.last d) = 0 := by
  rw [rowHomotopyRaw_pVal]
  simp [Fin.val_last]

lemma rowHomotopyRaw_qVal (i : Fin d) (x : LineAlg T d) (r s : Fin d) :
    (rowHomotopyRaw i x).qVal r s = 0 := rfl

lemma rowHomotopyRaw_mem (i : Fin d) (x : LineAlg T d) :
    rowHomotopyRaw i x ∈ rowSubmodule T d i := by
  change idem (T := T) (d := d) i.castSucc * rowHomotopyRaw i x = rowHomotopyRaw i x
  apply ext_val
  · intro r s
    rw [(idem_mul _ _).1]
    by_cases hr : r = i.castSucc
    · simp [hr]
    · rw [if_neg hr, rowHomotopyRaw_pVal]
      have h : ¬(r = i.castSucc ∧ s.val < d) := fun hc ↦ hr hc.1
      rw [dif_neg h]
  · intro r s
    rw [(idem_mul _ _).2]
    simp [rowHomotopyRaw_qVal]

/-- The explicit right contracting homotopy `hR : rowSubmodule T d i →ₗ[R] rowSubmodule T d i`. -/
def rowHomotopy (i : Fin d) : rowSubmodule T d i →ₗ[R] rowSubmodule T d i where
  toFun x := ⟨rowHomotopyRaw i x.1, rowHomotopyRaw_mem i x.1⟩
  map_add' x y := Subtype.ext <| ext_val
    (fun r s ↦ by
      simp only [Submodule.coe_add, add_pVal, rowHomotopyRaw_pVal]
      split_ifs <;> simp [add_qVal])
    (fun _ _ ↦ by simp [add_qVal, rowHomotopyRaw_qVal])
  map_smul' c x := Subtype.ext <| ext_val
    (fun r s ↦ by
      simp only [RingHom.id_apply, Submodule.coe_smul, smul_pVal, rowHomotopyRaw_pVal]
      split_ifs <;> simp [smul_qVal])
    (fun _ _ ↦ by simp [smul_qVal, rowHomotopyRaw_qVal])

lemma mul_deltaTotal_pVal_zero (x : LineAlg T d) (r : Fin (d + 1)) :
    (x * deltaTotal (T := T) (d := d)).pVal r 0 = 0 := by
  rw [mul_def, mul_pVal]
  simp [deltaTotal_pVal, deltaTotal_qVal, Fin.val_zero]

lemma mul_deltaTotal_pVal_succ (x : LineAlg T d) (r : Fin (d + 1)) (l : Fin d) :
    (x * deltaTotal (T := T) (d := d)).pVal r l.succ =
      -(sgn l.val • T.d (x.pVal r l.castSucc)) := by
  rw [mul_def, mul_pVal_succ]
  simp only [deltaTotal_pVal, deltaTotal_qVal, zero_mul, Finset.sum_const_zero, zero_sub]
  congr 1
  rw [Finset.sum_eq_single l]
  · simp
  · intro k _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ l) h

lemma mul_deltaTotal_qVal (x : LineAlg T d) (r l : Fin d) :
    (x * deltaTotal (T := T) (d := d)).qVal r l =
      x.pVal r.castSucc l.castSucc -
        (if hl : 0 < l.val then sgn l.val • T.d (x.qVal r ⟨l.val - 1, by omega⟩) else 0) := by
  rw [mul_def, mul_qVal]
  simp only [deltaTotal_pVal, deltaTotal_qVal, zero_mul, Finset.sum_const_zero, zero_add]
  congr 1
  · rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ l) h
  · rw [Finset.sum_eq_single l]
    · by_cases hl : 0 < l.val <;> simp [hl]
    · intro k _ hne
      by_cases hk : 0 < k.val <;> simp [hk, hne]
    · intro h; exact absurd (Finset.mem_univ l) h

/-- Exact right homotopy identity on `rowSubmodule T d i`:
`(hR x) * δ + hR (x * δ) = x`. -/
lemma rowHomotopy_spec (i : Fin d) (x : rowSubmodule T d i) :
    rowMulRight i (rowHomotopy i x) (deltaTotal (T := T) (d := d)) +
      rowHomotopy i (rowMulRight i x (deltaTotal (T := T) (d := d))) = x := by
  have hxp : ∀ r s, x.1.pVal r s = if r = i.castSucc then x.1.pVal i.castSucc s else 0 := by
    intro r s
    have h := congrArg (fun z ↦ z.pVal r s) x.2
    rw [(idem_mul _ _).1] at h
    by_cases hr : r = i.castSucc
    · subst hr; simp
    · rw [if_neg hr] at h; rw [if_neg hr, ← h]
  have hxq : ∀ r s, x.1.qVal r s = if r = i then x.1.qVal i s else 0 := by
    intro r s
    have h := congrArg (fun z ↦ z.qVal r s) x.2
    rw [(idem_mul _ _).2] at h
    by_cases hr : r = i
    · subst hr; simp
    · have hne : r.castSucc ≠ i.castSucc := fun hc ↦ hr (Fin.castSucc_injective d hc)
      rw [if_neg hne] at h; rw [if_neg hr, ← h]
  apply Subtype.ext; apply ext_val
  · intro r s
    change (rowHomotopyRaw i x.1 * deltaTotal).pVal r s +
      (rowHomotopyRaw i (x.1 * deltaTotal)).pVal r s = x.1.pVal r s
    refine Fin.cases ?_ (fun l ↦ ?_) s
    · -- s = 0
      rw [mul_deltaTotal_pVal_zero, zero_add]
      have h0lt : (0 : Fin (d + 1)).val < d := by have := i.isLt; simp; omega
      have h0eq : (0 : Fin (d + 1)) = (⟨0, h0lt⟩ : Fin d).castSucc := Fin.ext rfl
      rw [h0eq, rowHomotopyRaw_pVal_castSucc, hxp r]
      by_cases hr : r = i.castSucc
      · rw [if_pos hr, if_pos hr, mul_deltaTotal_qVal]
        simp [Fin.castSucc_mk]
      · rw [if_neg hr, if_neg hr]
    · -- s = l.succ
      rw [mul_deltaTotal_pVal_succ, rowHomotopyRaw_pVal_castSucc, rowHomotopyRaw_pVal]
      by_cases hr : r = i.castSucc
      · subst hr
        rw [if_pos rfl]
        by_cases hlt : l.succ.val < d
        · rw [dif_pos ⟨rfl, hlt⟩, mul_deltaTotal_qVal]
          have hpos : 0 < (⟨l.succ.val, hlt⟩ : Fin d).val := Nat.succ_pos l.val
          rw [dif_pos hpos]
          have hprev : (⟨(⟨l.succ.val, hlt⟩ : Fin d).val - 1, by omega⟩ : Fin d) = l :=
            Fin.ext (by simp)
          have hcs : (⟨l.succ.val, hlt⟩ : Fin d).castSucc = l.succ := Fin.ext rfl
          rw [hprev, hcs]
          have hsgn : sgn (⟨l.succ.val, hlt⟩ : Fin d).val = -sgn l.val := by
            change sgn (l.val + 1) = -sgn l.val
            exact sgn_succ l.val
          rw [hsgn, neg_zsmul, sub_neg_eq_add]
          abel
        · have hlast : l.succ = Fin.last d := Fin.ext (by
            have := l.isLt; simp only [Fin.val_succ, Fin.val_last] at hlt ⊢; omega)
          have hlv : l.val + 1 = d := by
            have := congrArg Fin.val hlast
            simpa only [Fin.val_succ, Fin.val_last] using this
          rw [dif_neg (fun hc ↦ hlt hc.2), add_zero, hlast,
            rowSubmodule_d_qVal_last_eq_zero x l hlv, smul_zero, neg_zero,
            rowSubmodule_pVal_last_eq_zero x]
      · rw [if_neg hr, map_zero, smul_zero, neg_zero, zero_add,
          dif_neg (fun hc ↦ hr hc.1), hxp r, if_neg hr]
  · intro r s
    change (rowHomotopyRaw i x.1 * deltaTotal).qVal r s +
      (rowHomotopyRaw i (x.1 * deltaTotal)).qVal r s = x.1.qVal r s
    rw [rowHomotopyRaw_qVal, add_zero, mul_deltaTotal_qVal, rowHomotopyRaw_pVal_castSucc]
    have hq0 : ∀ a b, (rowHomotopyRaw i x.1).qVal a b = 0 := fun _ _ ↦ rfl
    simp only [hq0, map_zero, smul_zero, dite_eq_ite, ite_self, sub_zero]
    rw [hxq r s]
    by_cases hr : r = i
    · subst hr; simp
    · have hne : r.castSucc ≠ i.castSucc := fun hc ↦ hr (Fin.castSucc_injective d hc)
      rw [if_neg hne, if_neg hr]

/-- Degree-shift compatibility of `rowHomotopy`:
`hR (x * e_{l+1}) = (hR x) * e_l` for `l : Fin d`. -/
lemma rowHomotopy_mul_idem_succ (i l : Fin d) (x : rowSubmodule T d i) :
    rowHomotopy i (rowMulRight i x (idem (T := T) (d := d) l.succ)) =
      rowMulRight i (rowHomotopy i x) (idem (T := T) (d := d) l.castSucc) := by
  apply Subtype.ext; apply ext_val
  · intro r s
    change (rowHomotopyRaw i (x.1 * idem l.succ)).pVal r s =
      (rowHomotopyRaw i x.1 * idem l.castSucc).pVal r s
    rw [(mul_idem _ _).1, rowHomotopyRaw_pVal]
    by_cases hrs : r = i.castSucc ∧ s.val < d
    · rw [dif_pos hrs, (mul_idem _ _).2]
      by_cases hsl : s = l.castSucc
      · subst hsl
        rw [if_pos rfl, rowHomotopyRaw_pVal_castSucc, if_pos hrs.1]
        have h : (⟨l.castSucc.val, hrs.2⟩ : Fin d) = l := Fin.ext rfl
        rw [h, if_pos rfl]
      · rw [if_neg hsl]
        have hne : (⟨s.val, hrs.2⟩ : Fin d).succ ≠ l.succ := fun hc ↦ by
          apply hsl
          apply Fin.ext
          have := congrArg Fin.val hc
          simpa using this
        rw [if_neg hne]
    · rw [dif_neg hrs]
      by_cases hsl : s = l.castSucc
      · rw [if_pos hsl, ← hsl, rowHomotopyRaw_pVal, dif_neg hrs]
      · rw [if_neg hsl]
  · intro r s
    change (rowHomotopyRaw i (x.1 * idem l.succ)).qVal r s =
      (rowHomotopyRaw i x.1 * idem l.castSucc).qVal r s
    rw [(mul_idem _ _).2]
    simp [rowHomotopyRaw_qVal]

/-- `hR (x * e_0) = 0`. -/
lemma rowHomotopy_mul_idem_zero (i : Fin d) (x : rowSubmodule T d i) :
    rowHomotopy i (rowMulRight i x (idem (T := T) (d := d) 0)) = 0 := by
  apply Subtype.ext; apply ext_val
  · intro r s
    change (rowHomotopyRaw i (x.1 * idem 0)).pVal r s = 0
    rw [rowHomotopyRaw_pVal]
    split_ifs with hrs
    · rw [(mul_idem _ _).2, if_neg (Fin.succ_ne_zero _)]
    · rfl
  · intro _ _; rfl

/-- `(hR x) * e_d = 0`. -/
lemma rowHomotopy_mul_idem_last (i : Fin d) (x : rowSubmodule T d i) :
    rowMulRight i (rowHomotopy i x) (idem (T := T) (d := d) (Fin.last d)) = 0 := by
  apply Subtype.ext; apply ext_val
  · intro r s
    change (rowHomotopyRaw i x.1 * idem (Fin.last d)).pVal r s = 0
    rw [(mul_idem _ _).1]
    split_ifs with hs
    · subst hs; exact rowHomotopyRaw_pVal_last i x.1 r
    · rfl
  · intro r s
    change (rowHomotopyRaw i x.1 * idem (Fin.last d)).qVal r s = 0
    rw [(mul_idem _ _).2]
    simp [rowHomotopyRaw_qVal]

end RowHomotopy

section AcyclicAndCogenerators

universe u

variable {k : Type u} [Field k] {T : DifferentialGradedAlgebra k} {d : ℕ}
variable [IsSupportedIn T d]

/-- Element-level acyclicity of a `LineAlg T d`-module `M`: every homogeneous cocycle in
`toDG M` is a coboundary of a homogeneous element of degree `n - 1`. -/
def IsAcyclicMod (M : ModuleCat (LineAlg T d)) : Prop :=
  ∀ (n : ℤ) (x : (toDG M).M),
    x ∈ (toDG M).grading n → (toDG M).d x = 0 →
      ∃ y ∈ (toDG M).grading (n - 1), (toDG M).d y = x

/-- Any module whose `toDG` admits a degree-`-1` contracting homotopy is acyclic. -/
lemma isAcyclicMod_of_contracting_homotopy {M : ModuleCat (LineAlg T d)}
    (h : (toDG M).M →ₗ[k] (toDG M).M)
    (hdeg : ∀ (n : ℤ) (x : (toDG M).M), x ∈ (toDG M).grading n → h x ∈ (toDG M).grading (n - 1))
    (hspec : ∀ x : (toDG M).M, (toDG M).d (h x) + h ((toDG M).d x) = x) :
    IsAcyclicMod M := by
  intro n x hx hdx
  refine ⟨h x, hdeg n x hx, ?_⟩
  have hs := hspec x
  rw [hdx, map_zero, add_zero] at hs
  exact hs

/-- Every shifted column `col j.succ` (`j : Fin d`) is acyclic. -/
lemma isAcyclicMod_col_succ (j : Fin d) :
    IsAcyclicMod (col (T := T) (d := d) j.succ) := by
  obtain ⟨h, hdeg, hspec⟩ := exists_contracting_homotopy_col_succ (T := T) (d := d) j
  exact isAcyclicMod_of_contracting_homotopy h hdeg hspec

/-- Acyclicity is preserved by cokernels of monomorphisms: if `0 → X₁ → X₂ → X₃ → 0` is short
exact and `X₁`, `X₂` are acyclic, then `X₃` is acyclic. -/
lemma isAcyclicMod_of_shortExact_left_mid (S : ShortComplex (ModuleCat (LineAlg T d)))
    (hS : S.ShortExact) (h₁ : IsAcyclicMod S.X₁) (h₂ : IsAcyclicMod S.X₂) :
    IsAcyclicMod S.X₃ := by
  have hinj : Function.Injective S.f := (ModuleCat.mono_iff_injective S.f).mp hS.mono_f
  have hsurj : Function.Surjective S.g := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g
  have hex : ∀ y : S.X₂, S.g y = 0 → ∃ x : S.X₁, S.f x = y := by
    intro y hy
    have hker : y ∈ LinearMap.ker S.g.hom := hy
    have hr := (ShortComplex.moduleCat_exact_iff S).mp hS.exact
    exact hr y hker
  intro n z hz hdz
  change z ∈ ToDG.grading (T := T) (d := d) (M := S.X₃) n at hz
  rw [ToDG.mem_grading_iff] at hz
  by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
  · rw [dif_pos hn] at hz
    let i₀ : Fin (d + 1) := ⟨(-n).toNat, by omega⟩
    have hi₀ : -(i₀.val : ℤ) = n := by simp [i₀]; omega
    obtain ⟨y₀, hy₀⟩ := hsurj z.val
    let y : (toDG S.X₂).M := ⟨idem (T := T) (d := d) i₀ • y₀⟩
    have hy_mem : y ∈ (toDG S.X₂).grading n := by
      change idem (T := T) (d := d) i₀ • (⟨y₀⟩ : ToDG T d S.X₂) ∈
        ToDG.grading (T := T) (d := d) (M := S.X₂) n
      rw [← hi₀]; exact ToDG.idem_smul_mem_grading i₀ _
    have hgy : S.g y.val = z.val := by
      change S.g (idem i₀ • y₀) = z.val
      rw [map_smul, hy₀]
      exact congrArg ToDG.val hz
    have hgdy : S.g ((toDG S.X₂).d y).val = 0 := by
      change S.g (deltaTotal • y.val) = 0
      rw [map_smul, hgy]
      exact congrArg ToDG.val hdz
    obtain ⟨x₀, hx₀⟩ := hex ((toDG S.X₂).d y).val hgdy
    have hdy_mem : (toDG S.X₂).d y ∈ (toDG S.X₂).grading (n + 1) :=
      (toDG S.X₂).d_mem n y hy_mem
    have hx_exists : ∃ x : (toDG S.X₁).M, x ∈ (toDG S.X₁).grading (n + 1) ∧ S.f x.val = ((toDG S.X₂).d y).val := by
      by_cases h1 : -(d : ℤ) ≤ n + 1 ∧ n + 1 ≤ 0
      · let i₁ : Fin (d + 1) := ⟨(-(n + 1)).toNat, by omega⟩
        have hi₁ : -(i₁.val : ℤ) = n + 1 := by simp [i₁]; omega
        refine ⟨⟨idem (T := T) (d := d) i₁ • x₀⟩, ?_, ?_⟩
        · change idem (T := T) (d := d) i₁ • (⟨x₀⟩ : ToDG T d S.X₁) ∈
            ToDG.grading (T := T) (d := d) (M := S.X₁) (n + 1)
          rw [← hi₁]; exact ToDG.idem_smul_mem_grading i₁ _
        · change S.f (idem i₁ • x₀) = ((toDG S.X₂).d y).val
          rw [map_smul, hx₀]
          change ((idem (T := T) (d := d) i₁ • (toDG S.X₂).d y)).val = ((toDG S.X₂).d y).val
          have hm := hdy_mem
          change (toDG S.X₂).d y ∈ ToDG.grading (T := T) (d := d) (M := S.X₂) (n + 1) at hm
          rw [ToDG.mem_grading_iff, dif_pos h1] at hm
          exact congrArg ToDG.val hm
      · have hdy0 : (toDG S.X₂).d y = 0 := by
          have hm := hdy_mem
          change (toDG S.X₂).d y ∈ ToDG.grading (T := T) (d := d) (M := S.X₂) (n + 1) at hm
          rw [ToDG.mem_grading_iff, dif_neg h1] at hm
          exact hm
        exact ⟨0, ((toDG S.X₁).grading (n + 1)).zero_mem, by rw [hdy0]; exact map_zero S.f.hom⟩
    obtain ⟨x, hx_mem, hfx⟩ := hx_exists
    have hdx : (toDG S.X₁).d x = 0 := by
      apply ToDG.ext
      apply hinj
      change S.f (deltaTotal • x.val) = S.f 0
      rw [map_smul, hfx, map_zero]
      have hdd := LinearMap.congr_fun (toDG S.X₂).d_comp_d y
      exact congrArg ToDG.val hdd
    obtain ⟨u, hu_mem, hdu⟩ := h₁ (n + 1) x hx_mem hdx
    have hu_mem' : u ∈ (toDG S.X₁).grading n := by
      have : n + 1 - 1 = n := by ring
      rwa [this] at hu_mem
    let fu : (toDG S.X₂).M := ((toDGFunctor (T := T) (d := d)).map S.f).toFun u
    have hfu_mem : fu ∈ (toDG S.X₂).grading n :=
      ((toDGFunctor (T := T) (d := d)).map S.f).map_grading n u hu_mem'
    have hdiff_mem : y - fu ∈ (toDG S.X₂).grading n :=
      ((toDG S.X₂).grading n).sub_mem hy_mem hfu_mem
    have hdiff_d : (toDG S.X₂).d (y - fu) = 0 := by
      rw [map_sub]
      have hdfu : (toDG S.X₂).d fu = (toDG S.X₂).d y := by
        apply ToDG.ext
        change deltaTotal • S.f u.val = ((toDG S.X₂).d y).val
        rw [← map_smul, ← hfx]
        exact congrArg S.f (congrArg ToDG.val hdu)
      rw [hdfu, sub_self]
    obtain ⟨v, hv_mem, hdv⟩ := h₂ n (y - fu) hdiff_mem hdiff_d
    refine ⟨((toDGFunctor (T := T) (d := d)).map S.g).toFun v,
      ((toDGFunctor (T := T) (d := d)).map S.g).map_grading (n - 1) v hv_mem, ?_⟩
    apply ToDG.ext
    change deltaTotal • S.g v.val = z.val
    rw [← map_smul]
    have hdv' : deltaTotal • v.val = y.val - S.f u.val := congrArg ToDG.val hdv
    rw [hdv', map_sub, hgy]
    have hgf : S.g (S.f u.val) = 0 := by
      have := congrArg (fun φ : S.X₁ ⟶ S.X₃ ↦ φ u.val) S.zero
      exact this
    rw [hgf, sub_zero]
  · rw [dif_neg hn] at hz
    subst hz
    exact ⟨0, ((toDG S.X₃).grading (n - 1)).zero_mem, map_zero _⟩

/-- The `k`-linear dual `Hom_k(e_{i.castSucc} Γ, k)` (`i : Fin d`) as a wrapper type carrying
the natural left `LineAlg T d`-module structure `(a • φ) x := φ (x * a)`. -/
structure RowDual (T : DifferentialGradedAlgebra k) (d : ℕ) [IsSupportedIn T d] (i : Fin d) where
  toLin : rowSubmodule T d i →ₗ[k] k

namespace RowDual

@[ext]
lemma ext {i : Fin d} {φ ψ : RowDual T d i} (h : φ.toLin = ψ.toLin) : φ = ψ := by
  cases φ; cases ψ; congr

instance (i : Fin d) : AddCommGroup (RowDual T d i) where
  add φ ψ := ⟨φ.toLin + ψ.toLin⟩
  zero := ⟨0⟩
  neg φ := ⟨-φ.toLin⟩
  sub φ ψ := ⟨φ.toLin - ψ.toLin⟩
  nsmul n φ := ⟨n • φ.toLin⟩
  zsmul n φ := ⟨n • φ.toLin⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' _ _ := ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- Left `LineAlg T d`-action on `RowDual T d i`: `(a • φ)(x) = φ(x * a)`. -/
instance (i : Fin d) : Module (LineAlg T d) (RowDual T d i) where
  smul a φ :=
    ⟨{ toFun := fun x ↦ φ.toLin (rowMulRight i x a)
       map_add' := fun x y ↦ by
         have h : rowMulRight i (x + y) a = rowMulRight i x a + rowMulRight i y a :=
           Subtype.ext (add_mul x.1 y.1 a)
         rw [h, map_add]
       map_smul' := fun c x ↦ by
         have h : rowMulRight i (c • x) a = c • rowMulRight i x a :=
           Subtype.ext (smul_mul_assoc c x.1 a)
         rw [h, map_smul, RingHom.id_apply] }⟩
  one_smul φ := ext <| LinearMap.ext fun x ↦ by
    change φ.toLin (rowMulRight i x 1) = φ.toLin x
    have h : rowMulRight i x 1 = x := Subtype.ext (mul_one x.1)
    rw [h]
  mul_smul a b φ := ext <| LinearMap.ext fun x ↦ by
    change φ.toLin (rowMulRight i x (a * b)) = φ.toLin (rowMulRight i (rowMulRight i x a) b)
    have h : rowMulRight i x (a * b) = rowMulRight i (rowMulRight i x a) b :=
      Subtype.ext (mul_assoc x.1 a b).symm
    rw [h]
  smul_zero a := ext <| LinearMap.ext fun _ ↦ rfl
  smul_add a φ ψ := ext <| LinearMap.ext fun _ ↦ rfl
  add_smul a b φ := ext <| LinearMap.ext fun x ↦ by
    change φ.toLin (rowMulRight i x (a + b)) = φ.toLin (rowMulRight i x a) + φ.toLin (rowMulRight i x b)
    have h : rowMulRight i x (a + b) = rowMulRight i x a + rowMulRight i x b :=
      Subtype.ext (mul_add x.1 a b)
    rw [h, map_add]
  zero_smul φ := ext <| LinearMap.ext fun x ↦ by
    change φ.toLin (rowMulRight i x 0) = 0
    have h : rowMulRight i x 0 = 0 := Subtype.ext (mul_zero x.1)
    rw [h, map_zero]

/-- Compatible `k`-module structure on `RowDual T d i` via `algebraMap k (LineAlg T d)`. -/
instance instModuleK (i : Fin d) : Module k (RowDual T d i) :=
  Module.compHom (RowDual T d i) (algebraMap k (LineAlg T d))

instance instIsScalarTower (i : Fin d) : IsScalarTower k (LineAlg T d) (RowDual T d i) where
  smul_assoc c a φ := by
    change (c • a) • φ = (algebraMap k (LineAlg T d) c) • (a • φ)
    rw [← mul_smul, Algebra.smul_def]

/-- `k`-linear equivalence between `RowDual T d i` and `rowSubmodule T d i →ₗ[k] k`. -/
def toLinEquiv (i : Fin d) : RowDual T d i ≃ₗ[k] (rowSubmodule T d i →ₗ[k] k) where
  toFun := RowDual.toLin
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c φ := LinearMap.ext fun x ↦ by
    change φ.toLin (rowMulRight i x (algebraMap k (LineAlg T d) c)) = c • φ.toLin x
    have h : rowMulRight i x (algebraMap k (LineAlg T d) c) = c • x := Subtype.ext (by
      change x.1 * algebraMap k (LineAlg T d) c = c • x.1
      rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one])
    rw [h, map_smul]

instance instModuleFinite [Module.Finite k T.A] (i : Fin d) :
    Module.Finite k (RowDual T d i) := by
  have : Module.Finite k (rowSubmodule T d i) := inferInstance
  have : Module.Finite k (rowSubmodule T d i →ₗ[k] k) :=
    Module.Finite.linearMap k k (rowSubmodule T d i) k
  exact Module.Finite.equiv (toLinEquiv (T := T) (d := d) i).symm

end RowDual

/-- The `i`-th acyclic injective cogenerator `rowDual i := Hom_k(e_{i.castSucc} Γ, k)`
in `ModuleCat (LineAlg T d)`. -/
abbrev rowDual (T : DifferentialGradedAlgebra k) (d : ℕ) [IsSupportedIn T d] (i : Fin d) :
    ModuleCat (LineAlg T d) :=
  ModuleCat.of (LineAlg T d) (RowDual T d i)

/-- **Fact 2a**: For each `i : Fin d`, `rowDual i` is an injective object of `ModuleCat (LineAlg T d)`. -/
lemma rowDual_injective (i : Fin d) : Injective (rowDual T d i) := by
  constructor
  intro X Y g f hf
  letI : Module k X := Module.compHom X (algebraMap k (LineAlg T d))
  letI : Module k Y := Module.compHom Y (algebraMap k (LineAlg T d))
  have hfinj : Function.Injective f := (ModuleCat.mono_iff_injective f).mp hf
  let fK : X →ₗ[k] Y :=
    { toFun := f
      map_add' := map_add f.hom
      map_smul' := fun c x ↦ map_smul f.hom (algebraMap k (LineAlg T d) c) x }
  have hfker : LinearMap.ker fK = ⊥ := LinearMap.ker_eq_bot.mpr hfinj
  obtain ⟨rK, hrK⟩ := fK.exists_leftInverse_of_injective hfker
  let idemMem : rowSubmodule T d i :=
    ⟨idem (T := T) (d := d) i.castSucc, by
      change idem i.castSucc * idem i.castSucc = idem i.castSucc
      rw [idem_mul_idem, if_pos rfl]⟩
  let φ : X →ₗ[k] k :=
    { toFun := fun x ↦ (g x).toLin idemMem
      map_add' := fun x₁ x₂ ↦ by
        show (g (x₁ + x₂)).toLin idemMem = (g x₁).toLin idemMem + (g x₂).toLin idemMem
        rw [map_add]; rfl
      map_smul' := fun c x ↦ by
        show (g (algebraMap k (LineAlg T d) c • x)).toLin idemMem = c * (g x).toLin idemMem
        rw [map_smul]
        change (g x).toLin (rowMulRight i idemMem (algebraMap k (LineAlg T d) c)) = c * (g x).toLin idemMem
        have h : rowMulRight i idemMem (algebraMap k (LineAlg T d) c) = c • idemMem :=
          Subtype.ext (by
            change idem i.castSucc * algebraMap k (LineAlg T d) c = c • idem i.castSucc
            rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one])
        rw [h, map_smul, smul_eq_mul] }
  let ψ : Y →ₗ[k] k := φ.comp rK
  have hψf : ∀ x : X, ψ (f x) = φ x := fun x ↦ by
    change φ (rK (fK x)) = φ x
    have := LinearMap.congr_fun hrK x
    dsimp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this]
  let liftHom : Y ⟶ rowDual T d i :=
    ModuleCat.ofHom
      { toFun := fun y ↦
          ⟨{ toFun := fun r ↦ ψ (r.1 • y)
             map_add' := fun r₁ r₂ ↦ by
               change ψ ((r₁.1 + r₂.1) • y) = ψ (r₁.1 • y) + ψ (r₂.1 • y)
               rw [add_smul, map_add]
             map_smul' := fun c r ↦ by
               change ψ ((c • r.1) • y) = c * ψ (r.1 • y)
               have h : (c • r.1) • y = algebraMap k (LineAlg T d) c • (r.1 • y) := by
                 rw [← mul_smul, Algebra.smul_def]
               rw [h]
               exact ψ.map_smul c (r.1 • y) }⟩
        map_add' := fun y₁ y₂ ↦ RowDual.ext <| LinearMap.ext fun r ↦ by
          change ψ (r.1 • (y₁ + y₂)) = ψ (r.1 • y₁) + ψ (r.1 • y₂)
          rw [smul_add, map_add]
        map_smul' := fun a y ↦ RowDual.ext <| LinearMap.ext fun r ↦ by
          change ψ (r.1 • (a • y)) = ψ ((r.1 * a) • y)
          rw [mul_smul] }
  refine ⟨liftHom, ?_⟩
  ext x r
  change ψ (r.1 • f x) = (g x).toLin r
  rw [← map_smul f.hom r.1 x, hψf (r.1 • x)]
  change (g (r.1 • x)).toLin idemMem = (g x).toLin r
  rw [map_smul g.hom]
  change (g x).toLin (rowMulRight i idemMem r.1) = (g x).toLin r
  have hr : rowMulRight i idemMem r.1 = r := Subtype.ext r.2
  rw [hr]

/-- **Fact 2b**: `toDG (rowDual i)` has an explicit contracting homotopy of degree `-1`
(the `k`-linear dual of `rowHomotopy i`). -/
lemma exists_contracting_homotopy_rowDual (i : Fin d) :
    ∃ h : (toDG (rowDual T d i)).M →ₗ[k] (toDG (rowDual T d i)).M,
      (∀ (n : ℤ) (x : (toDG (rowDual T d i)).M),
        x ∈ (toDG (rowDual T d i)).grading n → h x ∈ (toDG (rowDual T d i)).grading (n - 1)) ∧
      (∀ x : (toDG (rowDual T d i)).M,
        (toDG (rowDual T d i)).d (h x) + h ((toDG (rowDual T d i)).d x) = x) := by
  let h : (toDG (rowDual T d i)).M →ₗ[k] (toDG (rowDual T d i)).M :=
    { toFun := fun φ ↦ ⟨⟨φ.val.toLin.comp (rowHomotopy i)⟩⟩
      map_add' := fun _ _ ↦ ToDG.ext <| RowDual.ext <| LinearMap.ext fun _ ↦ rfl
      map_smul' := fun c φ ↦ ToDG.ext <| RowDual.ext <| LinearMap.ext fun r ↦ by
        change φ.val.toLin (rowMulRight i (rowHomotopy i r) (algebraMap k (LineAlg T d) c)) =
          φ.val.toLin (rowHomotopy i (rowMulRight i r (algebraMap k (LineAlg T d) c)))
        have h1 : rowMulRight i (rowHomotopy i r) (algebraMap k (LineAlg T d) c) =
            c • rowHomotopy i r := Subtype.ext (by
          change (rowHomotopy i r).1 * algebraMap k (LineAlg T d) c = c • (rowHomotopy i r).1
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one])
        have h2 : rowMulRight i r (algebraMap k (LineAlg T d) c) = c • r := Subtype.ext (by
          change r.1 * algebraMap k (LineAlg T d) c = c • r.1
          rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one])
        simp only [h1, h2, map_smul] }
  refine ⟨h, ?_, ?_⟩
  · intro n φ hφ
    change φ ∈ ToDG.grading (T := T) (d := d) (M := rowDual T d i) n at hφ
    change h φ ∈ ToDG.grading (T := T) (d := d) (M := rowDual T d i) (n - 1)
    rw [ToDG.mem_grading_iff] at hφ ⊢
    by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
    · rw [dif_pos hn] at hφ
      by_cases h1 : -(d : ℤ) ≤ n - 1 ∧ n - 1 ≤ 0
      · rw [dif_pos h1]
        let l : Fin d := ⟨(-n).toNat, by omega⟩
        have hl_cs : l.castSucc = ⟨(-n).toNat, by omega⟩ := Fin.ext rfl
        have hl_s : l.succ = ⟨(-(n - 1)).toNat, by omega⟩ := Fin.ext (by
          change (-n).toNat + 1 = (-(n - 1)).toNat; omega)
        apply ToDG.ext; apply RowDual.ext; ext r
        change φ.val.toLin (rowHomotopy i (rowMulRight i r (idem ⟨(-(n - 1)).toNat, by omega⟩))) =
          φ.val.toLin (rowHomotopy i r)
        rw [← hl_s, rowHomotopy_mul_idem_succ i l r, hl_cs]
        exact congrArg (fun z : ToDG T d (rowDual T d i) ↦ z.val.toLin (rowHomotopy i r)) hφ
      · rw [dif_neg h1]
        have hnd : n = -(d : ℤ) := by omega
        subst hnd
        have hlast : (⟨(-(-(d : ℤ))).toNat, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by
          change (-(-(d : ℤ))).toNat = d; omega)
        rw [hlast] at hφ
        apply ToDG.ext; apply RowDual.ext; ext r
        change φ.val.toLin (rowHomotopy i r) = 0
        have hφ' := congrArg (fun z : ToDG T d (rowDual T d i) ↦ z.val.toLin (rowHomotopy i r)) hφ
        change φ.val.toLin (rowMulRight i (rowHomotopy i r) (idem (Fin.last d))) =
          φ.val.toLin (rowHomotopy i r) at hφ'
        rw [rowHomotopy_mul_idem_last i r, map_zero] at hφ'
        exact hφ'.symm
    · rw [dif_neg hn] at hφ
      subst hφ
      rw [map_zero]
      split_ifs <;> simp
  · intro φ
    apply ToDG.ext; apply RowDual.ext; ext r
    change φ.val.toLin (rowHomotopy i (rowMulRight i r (deltaTotal (T := T) (d := d)))) +
      φ.val.toLin (rowMulRight i (rowHomotopy i r) (deltaTotal (T := T) (d := d))) = φ.val.toLin r
    rw [← map_add, add_comm, rowHomotopy_spec i r]

/-- Each `rowDual i` (`i : Fin d`) is acyclic. -/
lemma isAcyclicMod_rowDual (i : Fin d) : IsAcyclicMod (rowDual T d i) := by
  obtain ⟨h, hdeg, hspec⟩ := exists_contracting_homotopy_rowDual (T := T) (d := d) i
  exact isAcyclicMod_of_contracting_homotopy h hdeg hspec

/-- A finite Pi-type of injective `Γ`-modules is injective in `ModuleCat Γ`. -/
lemma injective_pi {Γ : Type u} [Ring Γ] {ι : Type u} (F : ι → ModuleCat.{u} Γ)
    [∀ a, Injective (F a)] :
    Injective (ModuleCat.of Γ (∀ a, F a)) := by
  constructor
  intro X Y g f hf
  have hlift : ∀ a : ι, ∃ h : Y ⟶ F a, f ≫ h = g ≫ ModuleCat.ofHom (LinearMap.proj a) := by
    intro a
    exact Injective.factors (g ≫ ModuleCat.ofHom (LinearMap.proj a)) f
  choose h hh using hlift
  let H : Y ⟶ ModuleCat.of Γ (∀ a, F a) :=
    ModuleCat.ofHom
      { toFun := fun y a ↦ h a y
        map_add' := fun y₁ y₂ ↦ funext fun a ↦ map_add (h a).hom y₁ y₂
        map_smul' := fun r y ↦ funext fun a ↦ map_smul (h a).hom r y }
  refine ⟨H, ?_⟩
  ext x a
  exact congrArg (fun φ : X ⟶ F a ↦ φ x) (hh a)

/-- Finite-dimensionality of a `LineAlg T d`-module over the base field `k`, using the
canonical `k`-scalar action via `algebraMap k (LineAlg T d)`. -/
def IsFiniteDimMod (M : ModuleCat.{u} (LineAlg T d)) : Prop :=
  @Module.Finite k M _ _ (Module.compHom M (algebraMap k (LineAlg T d)))

/-- **Fact 3**: Every finite-dimensional acyclic `Γ`-module `M` sits in a short exact sequence
`0 → M → I → C → 0` in `ModuleCat Γ` where `I` is injective, finite-dimensional, and acyclic,
and `C` is finite-dimensional and acyclic. -/
lemma exists_acyclic_injective_embedding [Module.Finite k T.A]
    (M : ModuleCat.{u} (LineAlg T d)) (hMfin : IsFiniteDimMod M) (hM : IsAcyclicMod M) :
    ∃ (I C : ModuleCat.{u} (LineAlg T d)) (S : ShortComplex (ModuleCat.{u} (LineAlg T d))),
      S.X₁ = M ∧ S.X₂ = I ∧ S.X₃ = C ∧ S.ShortExact ∧
      Injective I ∧ IsFiniteDimMod I ∧ IsAcyclicMod I ∧
      IsFiniteDimMod C ∧ IsAcyclicMod C := by
  letI : Module k M := Module.compHom M (algebraMap k (LineAlg T d))
  letI : IsScalarTower k (LineAlg T d) M :=
    { smul_assoc := fun c a m ↦ by
        change (c • a) • m = (algebraMap k (LineAlg T d) c) • (a • m)
        rw [← mul_smul, Algebra.smul_def] }
  haveI : Module.Finite k M := hMfin
  let N := Module.finrank k M
  let b : Module.Basis (Fin N) k M := Module.finBasis k M
  let ιType : Type u := ULift.{u} (Fin d × Fin N)
  let F : ιType → ModuleCat.{u} (LineAlg T d) := fun p ↦ rowDual T d p.down.1
  let I : ModuleCat.{u} (LineAlg T d) := ModuleCat.of (LineAlg T d) (∀ p : ιType, F p)
  haveI : ∀ p : ιType, Injective (F p) := fun p ↦ rowDual_injective p.down.1
  have hI_inj : Injective I := injective_pi F
  have hI_fin : IsFiniteDimMod I := by
    letI : Module k I := Module.compHom I (algebraMap k (LineAlg T d))
    haveI : Finite ιType := Finite.of_equiv (Fin d × Fin N) Equiv.ulift.symm
    haveI : ∀ p : ιType, Module.Finite k (F p) := fun p ↦ RowDual.instModuleFinite p.down.1
    let e : I ≃ₗ[k] (∀ p : ιType, F p) :=
      { toFun := id
        invFun := id
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact Module.Finite.equiv e.symm
  have hI_acyc : IsAcyclicMod I := by
    choose hs hdeg hspec using fun i : Fin d ↦ exists_contracting_homotopy_rowDual (T := T) (d := d) i
    let hI : (toDG I).M →ₗ[k] (toDG I).M :=
      { toFun := fun x ↦ ⟨fun p ↦ (hs p.down.1 ⟨x.val p⟩).val⟩
        map_add' := fun x y ↦ ToDG.ext <| funext fun p ↦ by
          exact congrArg ToDG.val (map_add (hs p.down.1) ⟨x.val p⟩ ⟨y.val p⟩)
        map_smul' := fun c x ↦ ToDG.ext <| funext fun p ↦ by
          exact congrArg ToDG.val (map_smul (hs p.down.1) c ⟨x.val p⟩) }
    refine isAcyclicMod_of_contracting_homotopy hI ?_ ?_
    · intro n x hx
      change x ∈ ToDG.grading (T := T) (d := d) (M := I) n at hx
      change hI x ∈ ToDG.grading (T := T) (d := d) (M := I) (n - 1)
      rw [ToDG.mem_grading_iff] at hx ⊢
      by_cases hn : -(d : ℤ) ≤ n ∧ n ≤ 0
      · rw [dif_pos hn] at hx
        have hxp : ∀ p : ιType, (⟨x.val p⟩ : ToDG T d (F p)) ∈ (toDG (F p)).grading n := fun p ↦ by
          change (⟨x.val p⟩ : ToDG T d (F p)) ∈ ToDG.grading (T := T) (d := d) (M := F p) n
          rw [ToDG.mem_grading_iff, dif_pos hn]
          exact ToDG.ext (congrFun (congrArg ToDG.val hx) p)
        by_cases h1 : -(d : ℤ) ≤ n - 1 ∧ n - 1 ≤ 0
        · rw [dif_pos h1]
          apply ToDG.ext; funext p
          have hp := hdeg p.down.1 n ⟨x.val p⟩ (hxp p)
          change hs p.down.1 ⟨x.val p⟩ ∈ ToDG.grading (T := T) (d := d) (M := F p) (n - 1) at hp
          rw [ToDG.mem_grading_iff, dif_pos h1] at hp
          exact congrArg ToDG.val hp
        · rw [dif_neg h1]
          apply ToDG.ext; funext p
          have hp := hdeg p.down.1 n ⟨x.val p⟩ (hxp p)
          change hs p.down.1 ⟨x.val p⟩ ∈ ToDG.grading (T := T) (d := d) (M := F p) (n - 1) at hp
          rw [ToDG.mem_grading_iff, dif_neg h1] at hp
          exact congrArg ToDG.val hp
      · rw [dif_neg hn] at hx
        subst hx
        rw [map_zero]
        split_ifs <;> simp
    · intro x
      apply ToDG.ext; funext p
      exact congrArg ToDG.val (hspec p.down.1 ⟨x.val p⟩)
  -- Construct the canonical evaluation map `ι : M ⟶ I`.
  let ι : M ⟶ I :=
    ModuleCat.ofHom
      { toFun := fun m p ↦
          ⟨{ toFun := fun r ↦ b.coord p.down.2 (r.1 • m)
             map_add' := fun r₁ r₂ ↦ by
               change b.coord p.down.2 ((r₁.1 + r₂.1) • m) =
                 b.coord p.down.2 (r₁.1 • m) + b.coord p.down.2 (r₂.1 • m)
               rw [add_smul, map_add]
             map_smul' := fun c r ↦ by
               change b.coord p.down.2 ((c • r.1) • m) = c * b.coord p.down.2 (r.1 • m)
               rw [smul_assoc, map_smul, smul_eq_mul] }⟩
        map_add' := fun m₁ m₂ ↦ funext fun p ↦ RowDual.ext <| LinearMap.ext fun r ↦ by
          change b.coord p.down.2 (r.1 • (m₁ + m₂)) =
            b.coord p.down.2 (r.1 • m₁) + b.coord p.down.2 (r.1 • m₂)
          rw [smul_add, map_add]
        map_smul' := fun a m ↦ funext fun p ↦ RowDual.ext <| LinearMap.ext fun r ↦ by
          change b.coord p.down.2 (r.1 • (a • m)) = b.coord p.down.2 ((r.1 * a) • m)
          rw [mul_smul] }
  have hι_inj : Function.Injective ι := by
    have hker : ∀ m : M, ι m = 0 → m = 0 := by
      intro m hm
      have hcoord : ∀ (i : Fin d) (r : rowSubmodule T d i), r.1 • m = 0 := by
        intro i r
        apply b.ext_elem
        intro t
        have h0 := congrArg (fun f : I ↦ (f ⟨(i, t)⟩).toLin r) hm
        change b.coord t (r.1 • m) = 0 at h0
        simpa [Module.Basis.coord_apply] using h0
      have hlayer : ∀ i : Fin d, idem (T := T) (d := d) i.castSucc • m = 0 := fun i ↦
        hcoord i ⟨idem (T := T) (d := d) i.castSucc, by
          change idem i.castSucc * idem i.castSucc = idem i.castSucc
          rw [idem_mul_idem, if_pos rfl]⟩
      have hsum : (∑ j : Fin (d + 1), idem (T := T) (d := d) j • m) = m := by
        rw [← Finset.sum_smul, sum_idem, one_smul]
      have hm_last : idem (T := T) (d := d) (Fin.last d) • m = m := by
        rw [Fin.sum_univ_castSucc] at hsum
        have hz : (∑ i : Fin d, idem (T := T) (d := d) i.castSucc • m) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ hlayer i
        rw [hz, zero_add] at hsum
        exact hsum
      have hm_mem : (⟨m⟩ : ToDG T d M) ∈ (toDG M).grading (-(d : ℤ)) := by
        change (⟨m⟩ : ToDG T d M) ∈ ToDG.grading (T := T) (d := d) (M := M) (-(d : ℤ))
        rw [ToDG.mem_grading_iff, dif_pos ⟨le_refl _, by omega⟩]
        have hlast : (⟨(-(-(d : ℤ))).toNat, by omega⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by
          change (-(-(d : ℤ))).toNat = d; omega)
        rw [hlast]
        exact ToDG.ext hm_last
      have hdm : (toDG M).d ⟨m⟩ = 0 := by
        apply ToDG.ext
        change deltaTotal (T := T) (d := d) • m = 0
        rcases Nat.eq_zero_or_pos d with hd0 | hdpos
        · subst hd0
          have hδ : deltaTotal (T := T) (d := 0) = 0 := by
            simp [deltaTotal]
          rw [hδ, zero_smul]
        · let iLast : Fin d := ⟨d - 1, by omega⟩
          have hiLast_succ : iLast.succ = Fin.last d := Fin.ext (by
            change d - 1 + 1 = d; omega)
          have hmem : idem (T := T) (d := d) iLast.castSucc * deltaTotal (T := T) (d := d) ∈
              rowSubmodule T d iLast := by
            change idem iLast.castSucc * (idem iLast.castSucc * deltaTotal) =
              idem iLast.castSucc * deltaTotal
            rw [← mul_assoc, idem_mul_idem, if_pos rfl]
          have h0 := hcoord iLast ⟨idem iLast.castSucc * deltaTotal, hmem⟩
          change (idem (T := T) (d := d) iLast.castSucc * deltaTotal (T := T) (d := d)) • m = 0 at h0
          rw [← deltaTotal_mul_idem_succ (T := T) (d := d) iLast, hiLast_succ, mul_smul, hm_last] at h0
          exact h0
      obtain ⟨y, hy_mem, hdy⟩ := hM (-(d : ℤ)) ⟨m⟩ hm_mem hdm
      have hy0 : y = 0 := by
        change y ∈ ToDG.grading (T := T) (d := d) (M := M) (-(d : ℤ) - 1) at hy_mem
        rw [ToDG.mem_grading_iff, dif_neg (by omega)] at hy_mem
        exact hy_mem
      rw [hy0, map_zero] at hdy
      exact (congrArg ToDG.val hdy).symm
    intro m₁ m₂ h
    have h0 : ι (m₁ - m₂) = 0 := by rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (hker (m₁ - m₂) h0)
  -- Quotient `C := I / range ι` and short exact sequence `0 → M → I → C → 0`.
  let Rng : Submodule (LineAlg T d) I := LinearMap.range ι.hom
  let C : ModuleCat (LineAlg T d) := ModuleCat.of (LineAlg T d) (I ⧸ Rng)
  let π : I ⟶ C := ModuleCat.ofHom (Submodule.mkQ Rng)
  let S : ShortComplex (ModuleCat (LineAlg T d)) :=
    { X₁ := M
      X₂ := I
      X₃ := C
      f := ι
      g := π
      zero := by
        ext m
        change Submodule.mkQ Rng (ι m) = 0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨m, rfl⟩ }
  have hS_mono : Mono S.f := (ModuleCat.mono_iff_injective ι).mpr hι_inj
  have hS_epi : Epi S.g := (ModuleCat.epi_iff_surjective π).mpr (Submodule.mkQ_surjective Rng)
  have hS_exact : S.Exact := by
    rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    change Submodule.mkQ Rng y = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    exact hy
  have hS : S.ShortExact := ShortComplex.ShortExact.mk hS_exact
  have hC_fin : IsFiniteDimMod C := by
    letI : Module k I := Module.compHom I (algebraMap k (LineAlg T d))
    letI : Module k C := Module.compHom C (algebraMap k (LineAlg T d))
    haveI : Module.Finite k I := hI_fin
    let πK : I →ₗ[k] C :=
      { toFun := π
        map_add' := map_add π.hom
        map_smul' := fun c y ↦ map_smul π.hom (algebraMap k (LineAlg T d) c) y }
    exact Module.Finite.of_surjective πK (Submodule.mkQ_surjective Rng)
  have hC_acyc : IsAcyclicMod C := isAcyclicMod_of_shortExact_left_mid S hS hM hI_acyc
  exact ⟨I, C, S, rfl, rfl, rfl, hS, hI_inj, hI_fin, hI_acyc, hC_fin, hC_acyc⟩

/-- **Dimension shifting on acyclic targets**: if `Ext¹_Γ(X, Z) = 0` for every finite-dimensional
acyclic `Γ`-module `Z`, then `Ext^{n+1}_Γ(X, Z) = 0` for all `n : ℕ` and all finite-dimensional
acyclic `Z`. -/
lemma ext_subsingleton_acyclic_of_ext_one [Module.Finite k T.A]
    (X : ModuleCat.{u} (LineAlg T d))
    (h1 : ∀ (Z : ModuleCat.{u} (LineAlg T d)),
      IsFiniteDimMod Z → IsAcyclicMod Z → Subsingleton (Ext.{u} X Z 1)) :
    ∀ (n : ℕ) (Z : ModuleCat.{u} (LineAlg T d)),
      IsFiniteDimMod Z → IsAcyclicMod Z → Subsingleton (Ext.{u} X Z (n + 1)) := by
  intro n
  induction n with
  | zero => exact h1
  | succ m ih =>
    intro Z hZfin hZacyc
    obtain ⟨I, C, S, hX₁, hX₂, hX₃, hS, hIinj, _, _, hCfin, hCacyc⟩ :=
      exists_acyclic_injective_embedding (T := T) (d := d) Z hZfin hZacyc
    subst hX₁; subst hX₂; subst hX₃
    haveI : Injective S.X₂ := hIinj
    haveI : Subsingleton (Ext.{u} X S.X₃ (m + 1)) := ih S.X₃ hCfin hCacyc
    refine subsingleton_of_forall_eq 0 fun e ↦ ?_
    have heI : e.comp (Ext.mk₀ S.f) (add_zero (m + 2)) = 0 :=
      Ext.eq_zero_of_injective _
    obtain ⟨c, hc⟩ := Ext.covariant_sequence_exact₁ X hS e heI (n₀ := m + 1) rfl
    have hc0 : c = 0 := Subsingleton.elim c 0
    rw [← hc, hc0, Ext.zero_comp]

end AcyclicAndCogenerators

end LineAlg

end IntegralARC.Line
