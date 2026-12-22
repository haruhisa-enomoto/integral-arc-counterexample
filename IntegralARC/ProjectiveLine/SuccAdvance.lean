/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.ProjectiveLine.Successor
public import IntegralARC.ProjectiveLine.GraphLocalTri
public import IntegralARC.ProjectiveLine.GradedVariations
public import IntegralARC.Kernel.ColumnRestrict
public import IntegralARC.Kernel.MatrixQI
public import IntegralARC.Kernel.LocalizeMatrix

/-! # Graph-module advance for the localized successor functor (Lemma 3.8)

Proves that the localized successor functor `rHomD (p1SuccBim R withPin)` sends the graph module
`L_n` (`graphRaw R n`) to `L_{n+1}` (`graphRaw R (n + 1)`) for every `n : ℕ`, `withPin : Bool`,
and commutative ring `R : Type`:

1. Equips `graphRaw R n` directly with a strict right DG `p1LocU R withPin`-module structure
   `graphLocU R withPin n` (zero differential, finite free `{0, 1}`-graded carrier, `η = 0` when
   `withPin = true`, and strict compatibility with `p1LocForgetU R`).
2. Introduces `TwistRow`, the concrete row-module presentation of
   `homPresentation (TwistEnd.bimodule T φ) N` for a zero-differential target `N`, and links it to
   `(homPresentation ...).module` via `HomModuleData.compare`.
3. Provides the graded differential and quasi-isomorphism lemmas for maps out of the small diagonal
   resolution `rightDiagonalResolution` into a target with nontrivial differential.
4. Constructs the explicit vertex-wise strong deformation retract between `graphMod R false (n + 1)`
   and `succRow R false n`, lifts it to a strict DG module quasi-isomorphism
   `rightDiagonalResolution (graphMod R false (n + 1)) ⟶ succRow R false n`, and extends it to
   `withPin = true`.
5. Deduces `p1Succ_rHom_graphLocU_iso` and `p1Succ_rHom_graph_iso`.
-/

@[expose] public noncomputable section

namespace IntegralARC.ProjectiveLine

open CategoryTheory MulOpposite TauCeti TauCeti.PathAlgebra
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Lift IntegralARC.Lift.QuiverDGData IntegralARC.Kernel
open scoped BigOperators

/-! ## Section 1: Strict `p1LocU` lift `graphLocU` of `graphRaw R n` -/

section GraphLocU

set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R]

/-- Unified graph DG module `L_n` over `p1Alg R withPin` (equals `graphModDiag R n` for
`withPin = false` and `graphModPin R n` for `withPin = true`). -/
abbrev graphMod (withPin : Bool) (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (p1Alg R withPin) :=
  (graphRaw R n).toDGMod withPin (graphRaw_closed R withPin n)

private lemma exists_linear_lift_fin {m : ℕ} {Z : Kernel.GradedComplex R} (hZ : Z.Acyclic)
    (q : ℤ) (u : (Fin m → R) →ₗ[R] Z.M) (hu : ∀ v, u v ∈ Z.grading (q + 1))
    (hd : ∀ v, Z.d (u v) = 0) :
    ∃ h : (Fin m → R) →ₗ[R] Z.M, (∀ v, h v ∈ Z.grading q) ∧ ∀ v, Z.d (h v) = u v := by
  classical
  have hstep : ∀ i : Fin m, ∃ w ∈ Z.grading q, Z.d w = u (Pi.single i 1) :=
    fun i ↦ hZ q (u (Pi.single i 1)) (hu _) (hd _)
  choose w hw hdw using hstep
  refine ⟨{ toFun := fun v ↦ ∑ i, v i • w i
            map_add' := fun a b ↦ by
              simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
            map_smul' := fun r a ↦ by
              simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] },
    fun v ↦ by
      change ∑ i, v i • w i ∈ Z.grading q
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (v i) (hw i),
    fun v ↦ ?_⟩
  change Z.d (∑ i, v i • w i) = u v
  rw [map_sum]
  calc ∑ i, Z.d (v i • w i)
      = ∑ i, v i • u (Pi.single i 1) := Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hdw i]
    _ = u (∑ i, v i • Pi.single i (1 : R)) := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
    _ = u v := congrArg u (funext fun j ↦ by
        rw [Finset.sum_apply, Finset.sum_eq_single j
          (fun i _ hi ↦ by rw [Pi.smul_apply, Pi.single_eq_of_ne hi.symm, smul_zero]) (by simp),
          Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one])

/-- Every `P1ZeroDiffRaw R` module is `VertexProjective` over `p1Data R withPin` (it has zero
differential and finite-rank free graded pieces concentrated in `{0, 1}`). -/
theorem p1ZeroDiffRaw_vertexProjective {withPin : Bool} (D : P1ZeroDiffRaw R)
    (hD : ∀ l : P1Label, (withPin = true ∨ l.isPin = false) →
      D.action withPin (p1LabelBoundary (withPin := withPin) R l) = 0) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    VertexProjective (D.toDGMod withPin hD) := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  intro Z hZ v u hue k hdeg hcl
  let in0 : (Fin (D.dim0 v) → R) →ₗ[R] D.Carrier :=
    { toFun := fun f w ↦ if h : w = v then h ▸ (f, (0 : Fin (D.dim1 v) → R)) else 0
      map_add' := fun a b ↦ funext fun w ↦ by
        by_cases h : w = v
        · subst h; simp
        · simp [h]
      map_smul' := fun r a ↦ funext fun w ↦ by
        by_cases h : w = v
        · subst h; simp
        · simp [h] }
  let in1 : (Fin (D.dim1 v) → R) →ₗ[R] D.Carrier :=
    { toFun := fun f w ↦ if h : w = v then h ▸ ((0 : Fin (D.dim0 v) → R), f) else 0
      map_add' := fun a b ↦ funext fun w ↦ by
        by_cases h : w = v
        · subst h; simp
        · simp [h]
      map_smul' := fun r a ↦ funext fun w ↦ by
        by_cases h : w = v
        · subst h; simp
        · simp [h] }
  have hin0_mem : ∀ f, in0 f ∈ (D.toDGMod withPin hD).grading 0 := fun f ↦ by
    change ∀ w, (in0 f w).2 = 0
    intro w; by_cases h : w = v
    · subst h; simp [in0]
    · simp [in0, h]
  have hin1_mem : ∀ f, in1 f ∈ (D.toDGMod withPin hD).grading 1 := fun f ↦ by
    change ∀ w, (in1 f w).1 = 0
    intro w; by_cases h : w = v
    · subst h; simp [in1]
    · simp [in1, h]
  have hcl' : ∀ y : D.Carrier, Z.d (u y) = 0 := fun y ↦ by
    rw [hcl y]; change _ • u 0 = 0; rw [map_zero, smul_zero]
  obtain ⟨h0, hh0_mem, hh0_d⟩ := exists_linear_lift_fin R hZ (k - 1) (u.comp in0)
    (fun f ↦ by
      have hm := hdeg 0 (in0 f) (hin0_mem f)
      rwa [show (0 : ℤ) + k = k - 1 + 1 by ring] at hm)
    (fun f ↦ hcl' (in0 f))
  obtain ⟨h1, hh1_mem, hh1_d⟩ := exists_linear_lift_fin R hZ k (u.comp in1)
    (fun f ↦ by
      have hm := hdeg 1 (in1 f) (hin1_mem f)
      rwa [show (1 : ℤ) + k = k + 1 by ring] at hm)
    (fun f ↦ hcl' (in1 f))
  let H : D.Carrier →ₗ[R] Z.M :=
    { toFun := fun y ↦ h0 (y v).1 + h1 (y v).2
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add, map_add]; abel
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, map_smul, smul_add,
          RingHom.id_apply] }
  have hproj : ∀ y : D.Carrier,
      (D.action withPin (eP1 (withPin := withPin) R v)).unop y = D.projV v y := fun y ↦ by
    rw [eP1, D.action_vertexIdempotent]; rfl
  refine ⟨H, fun y ↦ ?_, fun q y hy ↦ ?_, fun y ↦ ?_⟩
  · change h0 (((D.action withPin (eP1 (withPin := withPin) R v)).unop y) v).1 +
        h1 (((D.action withPin (eP1 (withPin := withPin) R v)).unop y) v).2 = H y
    rw [show (D.action withPin (eP1 (withPin := withPin) R v)).unop y = D.projV v y from hproj y,
      show D.projV v y v = y v from D.projV_apply_self v y]; rfl
  · by_cases hq0 : q = 0
    · subst hq0
      have hy2 : (y v).2 = 0 := hy v
      change h0 (y v).1 + h1 (y v).2 ∈ Z.grading (0 + (k - 1))
      rw [hy2, map_zero, add_zero, zero_add]; exact hh0_mem _
    · by_cases hq1 : q = 1
      · subst hq1
        have hy1 : (y v).1 = 0 := by
          have : y ∈ D.degSub 1 := hy
          simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
            AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at this
          exact this v
        change h0 (y v).1 + h1 (y v).2 ∈ Z.grading (1 + (k - 1))
        rw [hy1, map_zero, zero_add, show (1 : ℤ) + (k - 1) = k by ring]; exact hh1_mem _
      · have hy0 : y = 0 := by
          have : y ∈ D.degSub q := hy
          rwa [D.degSub_eq_bot hq0 hq1, Submodule.mem_bot] at this
        subst hy0; rw [map_zero]; exact Submodule.zero_mem _
  · change u y = Z.d (h0 (y v).1 + h1 (y v).2) + _ • H 0
    rw [map_zero, smul_zero, add_zero, map_add, hh0_d, hh1_d, LinearMap.comp_apply,
      LinearMap.comp_apply, ← map_add, ← hue y]
    congr 1
    change (D.action withPin (eP1 (withPin := withPin) R v)).unop y = _
    rw [show (D.action withPin (eP1 (withPin := withPin) R v)).unop y = D.projV v y from hproj y]
    funext w
    by_cases hw : w = v
    · subst hw
      have hi0 : in0 (y w).1 w = ((y w).1, 0) := by simp [in0]
      have hi1 : in1 (y w).2 w = (0, (y w).2) := by simp [in1]
      exact (D.projV_apply_self w y).trans <|
        (Prod.ext (add_zero (y w).1).symm (zero_add (y w).2).symm).trans
          (congrArg₂ (· + ·) hi0.symm hi1.symm)
    · have hi0 : in0 (y v).1 w = 0 := by simp [in0, hw]
      have hi1 : in1 (y v).2 w = 0 := by simp [in1, hw]
      exact (D.projV_apply_ne hw y).trans <|
        (add_zero (0 : (Fin (D.dim0 w) → R) × (Fin (D.dim1 w) → R))).symm.trans
          (congrArg₂ (· + ·) hi0.symm hi1.symm)

/-- Chosen Drinfeld-generator actions on `graphRaw R n` for `withPin = false`. -/
def graphLocUActF (n : ℕ) (k : Fin 10) :
    Fin (dtSizeF R k) → Fin (dtSizeF R k) → (graphRaw R n).Carrier →ₗ[R] (graphRaw R n).Carrier :=
  Classical.choose <|
    @exists_isDrinTestAction R _ 8 (p1DiagQuiver false) (p1QD R false)
      (graphMod R false n) (p1TestsU R false k)
      (p1ZeroDiffRaw_vertexProjective R (graphRaw R n) (graphRaw_closed R false n))
      (graphRaw_testsU_acyclic R false k n)

lemma graphLocUActF_spec (n : ℕ) (k : Fin 10) (a : Fin (dtSizeF R k)) :
    @IsDrinTestAction R _ 8 (p1DiagQuiver false) (p1QD R false)
      (graphMod R false n) (p1TestsU R false k) (graphLocUActF R n k) a :=
  Classical.choose_spec (
    @exists_isDrinTestAction R _ 8 (p1DiagQuiver false) (p1QD R false)
      (graphMod R false n) (p1TestsU R false k)
      (p1ZeroDiffRaw_vertexProjective R (graphRaw R n) (graphRaw_closed R false n))
      (graphRaw_testsU_acyclic R false k n)) a

/-- Cast-invariant Drinfeld-generator actions on `graphRaw R n` for `withPin = true`, reused
directly from `graphLocUActF R n`. -/
def graphLocUActT (n : ℕ) (k : Fin 10) :
    Fin (dtSizeT R k) → Fin (dtSizeT R k) → (graphRaw R n).Carrier →ₗ[R] (graphRaw R n).Carrier :=
  fun a b ↦ graphLocUActF R n k
    (cast (congrArg Fin (p1TestsU_size R k).symm) a)
    (cast (congrArg Fin (p1TestsU_size R k).symm) b)

lemma graphRaw_action_forget (n : ℕ) (a : pathAlgebra R (P1V false)) :
    (graphRaw R n).action true (p1ForgetAlgHom R a) = (graphRaw R n).action false a := by
  apply MulOpposite.unop_injective; apply LinearMap.ext; intro x
  exact (restrictForgetGraphModIso R n).hom.map_smul x a

private lemma cast_fin_cancel {m k : ℕ} (h : m = k) (a : Fin k) :
    cast (congrArg Fin h) (cast (congrArg Fin h.symm) a) = a := by
  subst h; rfl

lemma graphLocUActT_spec (n : ℕ) (k : Fin 10) (a : Fin (dtSizeT R k)) :
    @IsDrinTestAction R _ 8 (p1DiagQuiver true) (p1QD R true)
      (graphMod R true n) (p1TestsU R true k) (graphLocUActT R n k) a := by
  let cInv : Fin (dtSizeT R k) → Fin (dtSizeF R k) := cast (congrArg Fin (p1TestsU_size R k).symm)
  let cFwd : Fin (dtSizeF R k) → Fin (dtSizeT R k) := cast (congrArg Fin (p1TestsU_size R k))
  have hcf : ∀ x, cFwd (cInv x) = x := cast_fin_cancel (p1TestsU_size R k)
  have hfc : ∀ x, cInv (cFwd x) = x := cast_fin_cancel (p1TestsU_size R k).symm
  have hspec := graphLocUActF_spec R n k (cInv a)
  have hv_eq : ∀ x : Fin (dtSizeT R k),
      @DrinfeldTest.v R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k) x =
        @DrinfeldTest.v R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsU R false k) (cInv x) := by
    intro x
    have h := p1TestsU_v R k (cInv x)
    rw [show cast (congrArg Fin (p1TestsU_size R k)) (cInv x) = x from hcf x] at h
    exact h.symm
  have hd_eq : ∀ x : Fin (dtSizeT R k),
      @DrinfeldTest.deg R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k) x =
        @DrinfeldTest.deg R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsU R false k) (cInv x) := by
    intro x
    have h := p1TestsU_deg R k (cInv x)
    rw [show cast (congrArg Fin (p1TestsU_size R k)) (cInv x) = x from hcf x] at h
    exact h.symm
  have he_smul : ∀ (v : Fin 8) (y : (graphRaw R n).Carrier),
      ((graphRaw R n).action true (eP1 (withPin := true) R v)).unop y =
        ((graphRaw R n).action false (eP1 (withPin := false) R v)).unop y := fun v y ↦ by
    rw [← p1ForgetAlgHom_eP1, graphRaw_action_forget]
  refine @IsDrinTestAction.mk R _ 8 (p1DiagQuiver true) (p1QD R true)
      (graphMod R true n) (p1TestsU R true k) (graphLocUActT R n k) a
      (fun b y ↦ ?_) (fun b y ↦ ?_) (fun b q y hy ↦ ?_) (fun b q y hy ↦ ?_)
  · change graphLocUActF R n k (cInv a) (cInv b)
      (((graphRaw R n).action true (eP1 (withPin := true) R _)).unop y) = _
    rw [he_smul _ y, hv_eq a]
    exact @IsDrinTestAction.tgt R _ 8 (p1DiagQuiver false) (p1QD R false)
      (graphMod R false n) (p1TestsU R false k) (graphLocUActF R n k) (cInv a) hspec (cInv b) y
  · change ((graphRaw R n).action true (eP1 (withPin := true) R _)).unop
      (graphLocUActF R n k (cInv a) (cInv b) y) = _
    rw [he_smul _ _, hv_eq b]
    exact @IsDrinTestAction.src R _ 8 (p1DiagQuiver false) (p1QD R false)
      (graphMod R false n) (p1TestsU R false k) (graphLocUActF R n k) (cInv a) hspec (cInv b) y
  · have hm := @IsDrinTestAction.mem R _ 8 (p1DiagQuiver false) (p1QD R false)
      (graphMod R false n) (p1TestsU R false k) (graphLocUActF R n k) (cInv a) hspec (cInv b) q y hy
    change graphLocUActF R n k (cInv a) (cInv b) y ∈ (graphRaw R n).degSub (q + (_ - _ - 1))
    rw [hd_eq a, hd_eq b]; exact hm
  · have hF := @IsDrinTestAction.d_eq R _ 8 (p1DiagQuiver false) (p1QD R false)
      (graphMod R false n) (p1TestsU R false k) (graphLocUActF R n k) (cInv a) hspec (cInv b) q y hy
    change (0 : (graphRaw R n).Carrier) = graphLocUActF R n k (cInv a) (cInv b) 0 + _ at hF
    change (0 : (graphRaw R n).Carrier) = graphLocUActF R n k (cInv a) (cInv b) 0 + _
    rw [map_zero, zero_add] at hF ⊢
    have hds : @dSign R _ 8 (p1DiagQuiver true) (p1QD R true) (p1TestsU R true k) a =
        @dSign R _ 8 (p1DiagQuiver false) (p1QD R false) (p1TestsU R false k) (cInv a) := by
      dsimp only [dSign]; rw [hd_eq a]
    have hsum : ∀ (g : Fin (dtSizeT R k) → (graphRaw R n).Carrier),
        ∑ c : Fin (dtSizeT R k), g c = ∑ c : Fin (dtSizeF R k), g (cFwd c) := fun g ↦ by
      rw [← Equiv.sum_comp (finCongr (p1TestsU_size R k))]
      refine Finset.sum_congr rfl fun c _ ↦ congrArg g ?_
      have : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : Fin m₁), (finCongr h z : Fin m₂) = cast (congrArg Fin h) z := by
        rintro _ _ rfl _; rfl
      exact this _ _
    have hδ_smul : ∀ (x z : Fin (dtSizeT R k)) (w : (graphRaw R n).Carrier),
        ((graphRaw R n).action true (@DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true)
          (p1TestsU R true k) x z)).unop w =
        ((graphRaw R n).action false (@DrinfeldTest.δ R _ 8 (p1DiagQuiver false) (p1QD R false)
          (p1TestsU R false k) (cInv x) (cInv z))).unop w := fun x z w ↦ by
      rw [← graphRaw_action_forget]
      have h := p1ForgetAlgHom_p1TestsU_delta R k (cInv x) (cInv z)
      rw [show cast (congrArg Fin (p1TestsU_size R k)) (cInv x) = x from hcf x,
        show cast (congrArg Fin (p1TestsU_size R k)) (cInv z) = z from hcf z] at h
      rw [h]
    have hab : (cInv a = cInv b) ↔ (a = b) :=
      ⟨fun h ↦ by have := congrArg cFwd h; rwa [hcf, hcf] at this, fun h ↦ by rw [h]⟩
    refine hF.trans (congrArg ((q.negOnePow : ℤ) • ·) ?_)
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_
    · by_cases h : a = b
      · rw [ite_eq_left (hab.mpr h), ite_eq_left h, hds]
        congr 1
        change ((graphRaw R n).action false (eP1 (withPin := false) R _)).unop y =
          ((graphRaw R n).action true (eP1 (withPin := true) R _)).unop y
        rw [hv_eq a, he_smul]
      · simp only [hab.not.mpr h, h, ↓reduceIte]
    · rw [hds]; congr 1; symm; rw [hsum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change graphLocUActF R n k (cInv (cFwd c)) (cInv b)
        (((graphRaw R n).action true (@DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true)
          (p1TestsU R true k) a (cFwd c))).unop y) = _
      rw [hδ_smul a (cFwd c) y, hfc c]; exact rfl
    · rw [hds]; congr 1; symm; rw [hsum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change ((graphRaw R n).action true (@DrinfeldTest.δ R _ 8 (p1DiagQuiver true) (p1QD R true)
          (p1TestsU R true k) (cFwd c) b)).unop (graphLocUActF R n k (cInv a) (cInv (cFwd c)) y) = _
      rw [hfc c, hδ_smul (cFwd c) b, hfc c]; exact rfl

/-- Assemble the right DG `p1LocU`-module extending `graphMod R withPin n` from a family of
`IsDrinTestAction` operators. -/
def graphLocUEval (withPin : Bool) (n : ℕ)
    (F : ∀ k : Fin 10,
      Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin k)) →
      Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin k)) →
      (graphRaw R n).Carrier →ₗ[R] (graphRaw R n).Carrier)
    (hF : ∀ k a, @IsDrinTestAction R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
      (graphMod R withPin n) (p1TestsU R withPin k) (F k) a) :
    @QuiverEvaluation R _ 8
      (@drinQuiver R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10) (p1TestsU R withPin))
      (Module.End R (graphRaw R n).Carrier)ᵐᵒᵖ _ _ :=
  letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let Y := graphMod R withPin n
  @QuiverEvaluation.mk R _ 8 (drinQuiver (p1TestsU R withPin)) (Module.End R Y.M)ᵐᵒᵖ _ _
    (fun v ↦ oldAct Y (vertexIdempotent R v))
    (CompleteOrthogonalIdempotents.map (f := (oldAct Y).toRingHom)
      (completeOrthogonalIdempotents_vertexIdempotent R (Fin 8)))
    (fun {_ _} g ↦ match g with
      | Sum.inl α => oldAct Y (@ofArrow R (Fin 8) _ _ _ _ α)
      | Sum.inr β => op (F β.k β.a β.b))
    (fun {u v} g ↦ by
      rcases g with α | ⟨k, a, b, rfl, rfl⟩
      · exact ((map_mul (oldAct Y) _ _).symm).trans
          (congrArg _ (@vertexIdempotent_mul_ofArrow_self R (Fin 8) _ _ _ _ α))
      · exact unop_injective (LinearMap.ext fun y ↦ (hF k a).tgt b y))
    (fun {u v} g ↦ by
      rcases g with α | ⟨k, a, b, rfl, rfl⟩
      · exact ((map_mul (oldAct Y) _ _).symm).trans
          (congrArg _ (@ofArrow_mul_vertexIdempotent_self R (Fin 8) _ _ _ _ α))
      · exact unop_injective (LinearMap.ext fun y ↦ (hF k a).src b y))

lemma graphLocU_isArrowAction (withPin : Bool) (n : ℕ)
    (F : ∀ k : Fin 10,
      Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin k)) →
      Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin k)) →
      (graphRaw R n).Carrier →ₗ[R] (graphRaw R n).Carrier)
    (hF : ∀ k a, @IsDrinTestAction R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
      (graphMod R withPin n) (p1TestsU R withPin k) (F k) a) :
    letI : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
    let ρ := @QuiverEvaluation.algHom R _ 8 (drinQuiver (p1TestsU R withPin)) _ _ _
      (graphLocUEval R withPin n F hF)
    @IsArrowAction R _ 8 (drinQuiver (p1TestsU R withPin)) _
      (graphMod R withPin n) (drinData (p1TestsU R withPin)) ρ := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let Y := graphMod R withPin n
  let T := p1TestsU R withPin
  let ev := graphLocUEval R withPin n F hF
  let ρ := @QuiverEvaluation.algHom R _ 8 (drinQuiver T) _ _ _ ev
  have hρ_incl : ∀ x : (p1Alg R withPin).A, ρ (drinInclAlg T x) = oldAct Y x := fun x ↦ by
    have h : ρ.comp (drinInclAlg T) = oldAct Y := by
      refine algHom_ext_vertexIdempotent_ofArrow R (fun v ↦ ?_) (fun {i j} α ↦ ?_)
      · rw [AlgHom.comp_apply, drinInclAlg_vertexIdempotent]
        exact @QuiverEvaluation.algHom_idem R _ 8 (drinQuiver T) _ _ _ ev v
      · rw [AlgHom.comp_apply, drinInclAlg_ofArrow]
        exact @QuiverEvaluation.algHom_arrow R _ 8 (drinQuiver T) _ _ _ ev i j (Sum.inl α)
    exact DFunLike.congr_fun h x
  have hact_incl : ∀ (x : (p1Alg R withPin).A) (y : Y.M), act ρ (drinInclAlg T x) y = (oldAct Y x).unop y :=
    fun x y ↦ congrArg (fun φ ↦ φ.unop y) (hρ_incl x)
  have hact_gen : ∀ k a b (y : Y.M), act ρ (drinGen T k a b) y = F k a b y := fun k a b y ↦ by
    unfold drinGen act ρ
    exact congrArg (fun φ ↦ φ.unop y)
      (@QuiverEvaluation.algHom_arrow R _ 8 (drinQuiver T) _ _ _ ev _ _ (drinArrow T k a b))
  have hact_vtx : ∀ v (y : Y.M),
      act ρ (@vertexIdempotent R (Fin 8) _ (drinQuiver T) v) y = (oldAct Y (vertexIdempotent R v)).unop y :=
    fun v y ↦ by rw [← drinInclAlg_vertexIdempotent T v, hact_incl]
  have hact_old : ∀ {i j : Fin 8} (α : i ⟶ j) (y : Y.M),
      act ρ (@ofArrow R (Fin 8) _ (drinQuiver T) i j (Sum.inl α)) y = (oldAct Y (ofArrow α)).unop y :=
    fun α y ↦ by rw [← drinInclAlg_ofArrow T α, hact_incl]
  refine @IsArrowAction.mk R _ 8 (drinQuiver T) _ Y (drinData T) ρ ?_ ?_ ?_ ?_
  · intro v m y hy
    rw [hact_vtx]
    have hm := Y.smul_mem m 0 y (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver withPin) v) hy
      (vertexIdempotent_mem_gradeBy_zero (p1QD R withPin).degree v)
    rw [add_zero] at hm; exact hm
  · intro v y; exact (map_zero (ρ _).unop).symm
  · intro i j g m y hy
    rcases g with α | ⟨k, a, b, rfl, rfl⟩
    · rw [hact_old]; exact Y.smul_mem m _ y _ hy (ofArrow_mem_gradeBy _ α)
    · change act ρ (drinGen T k a b) y ∈ _; rw [hact_gen]; exact (hF k a).mem b m y hy
  · intro i j g m y hy
    rcases g with α | ⟨k, a, b, rfl, rfl⟩
    · change Y.d (act ρ _ y) = act ρ _ (Y.d y) + (m.negOnePow : ℤ) • act ρ (drinInclAlg T ((p1QD R withPin).boundary α)) y
      rw [hact_old, hact_old, hact_incl]
      have h := Y.leibniz m _ y (ofArrow α) hy (ofArrow_mem_gradeBy _ α)
      rwa [show (p1QD R withPin).algebra.d (ofArrow α) = (p1QD R withPin).boundary α from
        liftDerivation_ofArrow _ _ _ (p1QD R withPin).boundary_right α] at h
    · change Y.d (act ρ (drinGen T k a b) y) =
          act ρ (drinGen T k a b) (Y.d y) + (m.negOnePow : ℤ) • act ρ (drinGenBoundary T k a b) y
      have hite_act : act ρ (if a = b then dSign (p1QD R withPin) (T k) a •
          @vertexIdempotent R (Fin 8) _ (drinQuiver T) ((T k).v a) else 0) y =
          if a = b then dSign (p1QD R withPin) (T k) a • (oldAct Y (vertexIdempotent R ((T k).v a))).unop y else 0 := by
        split_ifs
        · rw [← hact_vtx _ y]; exact congrArg (fun φ ↦ φ.unop y) (map_zsmul ρ _ _)
        · exact congrArg (fun φ ↦ φ.unop y) (map_zero ρ)
      have hs1 : ∑ c, act ρ (drinDelta T k a c * drinGen T k c b) y =
          ∑ c, F k c b ((oldAct Y ((T k).δ a c)).unop y) :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [show act ρ (drinDelta T k a c * drinGen T k c b) y =
              act ρ (drinGen T k c b) (act ρ (drinDelta T k a c) y) from
                congrArg (fun φ ↦ φ.unop y) (map_mul ρ _ _),
            drinDelta, hact_incl, hact_gen]
      have hs2 : ∑ c, act ρ (drinGen T k a c * drinDelta T k c b) y =
          ∑ c, (oldAct Y ((T k).δ c b)).unop (F k a c y) :=
        Finset.sum_congr rfl fun c _ ↦ by
          rw [show act ρ (drinGen T k a c * drinDelta T k c b) y =
              act ρ (drinDelta T k c b) (act ρ (drinGen T k a c) y) from
                congrArg (fun φ ↦ φ.unop y) (map_mul ρ _ _),
            drinDelta, hact_gen, hact_incl]
      have hbd := @IsDrinTestAction.d_eq R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
        Y (T k) (F k) a (hF k a) b m y hy
      rw [hact_gen, hact_gen]
      refine hbd.trans ?_
      have hsub : ∀ u v : (drinAlg T).A, act ρ (u - v) y = act ρ u y - act ρ v y :=
        fun u v ↦ congrArg (fun φ ↦ φ.unop y) (map_sub ρ u v)
      have hzsm : ∀ (z : ℤ) (u : (drinAlg T).A), act ρ (z • u) y = z • act ρ u y :=
        fun z u ↦ congrArg (fun φ ↦ φ.unop y) (map_zsmul ρ z u)
      have hsm : ∀ (g : Fin (T k).size → (drinAlg T).A), act ρ (∑ c, g c) y = ∑ c, act ρ (g c) y := by
        intro g
        rw [act, map_sum, Finset.unop_sum, LinearMap.sum_apply]
      change _ + _ • _ = _ + _ • act ρ _ y
      congr 1; congr 1
      rw [drinGenBoundary, hsub, hsub, hite_act, hzsm, hzsm, hsm, hsm, hs1, hs2]; rfl

/-- Unified Drinfeld-generator actions on `graphRaw R n`. -/
def graphLocUAct (withPin : Bool) (n : ℕ) (k : Fin 10) :
    Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin k)) →
    Fin (@DrinfeldTest.size R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (p1TestsU R withPin k)) →
    (graphRaw R n).Carrier →ₗ[R] (graphRaw R n).Carrier :=
  match withPin with
  | false => graphLocUActF R n k
  | true => graphLocUActT R n k

lemma graphLocUAct_spec (withPin : Bool) (n : ℕ) (k : Fin 10) (a : Fin _) :
    @IsDrinTestAction R _ 8 (p1DiagQuiver withPin) (p1QD R withPin)
      (graphMod R withPin n) (p1TestsU R withPin k) (graphLocUAct R withPin n k) a := by
  cases withPin with
  | false => exact graphLocUActF_spec R n k a
  | true => exact graphLocUActT_spec R n k a

/-- Strict right DG `p1LocU R withPin`-module lifting `graphMod R withPin n`, with underlying
carrier `(graphRaw R n).Carrier`, grading `(graphRaw R n).degSub`, zero differential, `η = 0` when
`withPin = true`, and strict compatibility with `p1LocForgetU R`. -/
def graphLocU (withPin : Bool) (n : ℕ) : DifferentialGradedModule.{0, 0, 0} (p1LocU R withPin) :=
  @extendModule R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10) (p1TestsU R withPin))
    (p1Alg R withPin) (graphMod R withPin n)
    (@drinData R _ 8 (p1DiagQuiver withPin) (p1QD R withPin) (Fin 10) (p1TestsU R withPin))
    _ (graphLocU_isArrowAction R withPin n (graphLocUAct R withPin n) (graphLocUAct_spec R withPin n))

lemma graphLocU_smul_incl (withPin : Bool) (n : ℕ) (a : (p1Alg R withPin).A)
    (y : (graphRaw R n).Carrier) :
    (graphLocU R withPin n).rmodule.smul (op ((p1LocUHom R withPin).toAlgebraHom a)) y =
      ((graphRaw R n).action withPin a).unop y := by
  let : Quiver.{0} (Fin 8) := p1DiagQuiver withPin
  let T := p1TestsU R withPin
  let ev := graphLocUEval R withPin n (graphLocUAct R withPin n) (graphLocUAct_spec R withPin n)
  have h : (@QuiverEvaluation.algHom R _ 8 (drinQuiver T) _ _ _ ev).comp (drinInclAlg T) =
      oldAct (graphMod R withPin n) :=
    algHom_ext_vertexIdempotent_ofArrow R
      (fun v ↦ by rw [AlgHom.comp_apply, drinInclAlg_vertexIdempotent]; exact @QuiverEvaluation.algHom_idem R _ 8 (drinQuiver T) _ _ _ ev v)
      (fun {i j} α ↦ by rw [AlgHom.comp_apply, drinInclAlg_ofArrow]; exact @QuiverEvaluation.algHom_arrow R _ 8 (drinQuiver T) _ _ _ ev i j (Sum.inl α))
  exact congrArg (fun φ ↦ φ.unop y) (DFunLike.congr_fun h a)

/-- Restricting `graphLocU R withPin n` along `p1LocUHom R withPin` is strictly isomorphic to
`graphMod R withPin n`. -/
def graphLocU_restrictIso (withPin : Bool) (n : ℕ) :
    restrictScalars (p1LocUHom R withPin) (graphLocU R withPin n) ≅ graphMod R withPin n where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun y a ↦ graphLocU_smul_incl R withPin n a y
      map_grading := fun _ _ hy ↦ hy
      map_d := rfl }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun y a ↦ (graphLocU_smul_incl R withPin n a y).symm
      map_grading := fun _ _ hy ↦ hy
      map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- On `graphLocU R true n`, the pin arrow `η` acts by `0`. -/
theorem graphLocU_eta (n : ℕ) (y : (graphRaw R n).Carrier) :
    (graphLocU R true n).rmodule.smul (op ((p1LocUHom R true).toAlgebraHom (aEta R))) y = 0 := by
  rw [graphLocU_smul_incl]
  change ((graphRaw R n).action true (ofArrow (k := R) (Q := P1V true) mkEta)).unop y = 0
  rw [(graphRaw R n).action_ofArrow]
  funext w
  by_cases hw : w = 5
  · subst hw; rfl
  · exact (graphRaw R n).labelEnd_apply_ne hw y

lemma graphLocU_smul_forget (n : ℕ) (u : (p1LocU R false).A) (y : (graphRaw R n).Carrier) :
    (graphLocU R true n).rmodule.smul (op ((p1LocForgetU R).toAlgebraHom u)) y =
      (graphLocU R false n).rmodule.smul (op u) y := by
  let evF := graphLocUEval R false n (graphLocUActF R n) (graphLocUActF_spec R n)
  let evT := graphLocUEval R true n (graphLocUActT R n) (graphLocUActT_spec R n)
  let ρF := @QuiverEvaluation.algHom R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false)) _ _ _ evF
  let ρT := @QuiverEvaluation.algHom R _ 8
    (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) _ _ _ evT
  have heq : ρT.comp (p1LocForgetU R).toAlgebraHom = ρF := by
    refine @drinAlg_ext R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false)
      _ _ _ _ _ (fun x ↦ ?_) (fun k a b ↦ ?_)
    · apply MulOpposite.unop_injective; apply LinearMap.ext; intro z
      change (graphLocU R true n).rmodule.smul (op ((p1LocForgetU R).toAlgebraHom ((p1LocUHom R false).toAlgebraHom x))) z =
        (graphLocU R false n).rmodule.smul (op ((p1LocUHom R false).toAlgebraHom x)) z
      rw [p1LocForgetU_apply_incl, graphLocU_smul_incl, graphLocU_smul_incl]
      exact congrArg (fun φ ↦ φ.unop z) (graphRaw_action_forget R n x)
    · change ρT ((p1LocForgetU R).toAlgebraHom _) = ρF _
      rw [p1LocForgetU_apply_gen]
      have hT : ρT (@drinGen R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true) k
          (cast (congrArg Fin (p1TestsU_size R k)) a) (cast (congrArg Fin (p1TestsU_size R k)) b)) =
          op (graphLocUActT R n k
            (cast (congrArg Fin (p1TestsU_size R k)) a) (cast (congrArg Fin (p1TestsU_size R k)) b)) := by
        unfold drinGen
        exact @QuiverEvaluation.algHom_arrow R _ 8
          (@drinQuiver R _ 8 (p1DiagQuiver true) (p1QD R true) (Fin 10) (p1TestsU R true)) _ _ _ evT _ _ _
      have hF : ρF (@drinGen R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false) k a b) =
          op (graphLocUActF R n k a b) := by
        unfold drinGen
        exact @QuiverEvaluation.algHom_arrow R _ 8
          (@drinQuiver R _ 8 (p1DiagQuiver false) (p1QD R false) (Fin 10) (p1TestsU R false)) _ _ _ evF _ _ _
      rw [hT, hF, graphLocUActT, cast_fin_cancel (p1TestsU_size R k).symm,
        cast_fin_cancel (p1TestsU_size R k).symm]
  exact congrArg (fun φ ↦ φ.unop y) (DFunLike.congr_fun heq u)

/-- Restricting `graphLocU R true n` along `p1LocForgetU R` is strictly isomorphic to
`graphLocU R false n`. -/
def graphLocU_forgetIso (n : ℕ) :
    restrictScalars (p1LocForgetU R) (graphLocU R true n) ≅ graphLocU R false n where
  hom :=
    { toFun := LinearMap.id
      map_smul := fun y u ↦ graphLocU_smul_forget R n u y
      map_grading := fun _ _ hy ↦ hy
      map_d := rfl }
  inv :=
    { toFun := LinearMap.id
      map_smul := fun y u ↦ (graphLocU_smul_forget R n u y).symm
      map_grading := fun _ _ hy ↦ hy
      map_d := rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma graphLocU_d (withPin : Bool) (n : ℕ) : (graphLocU R withPin n).d = 0 := by
  cases withPin <;> rfl

end GraphLocU

/-! ## Section 2: Concrete row model `TwistRow` for `Hom_S(TwistCol T, N)` -/

namespace TwistRow

set_option backward.isDefEq.respectTransparency false

variable {k : Type} [CommRing k] {S : DifferentialGradedAlgebra.{0, 0} k}
  {ι : Type} [Fintype ι] [DecidableEq ι] (T : TwistCol.Data S ι)
  (N : DifferentialGradedModule.{0, 0, 0} S)

local instance : Module S.Aᵐᵒᵖ N.M := N.rmodule
local instance : IsScalarTower k S.Aᵐᵒᵖ N.M := N.isScalarTower

private lemma smul_comm' (c : k) (a : S.A) (x : N.M) : op a • (c • x) = c • (op a • x) := by
  rw [← smul_one_smul S.Aᵐᵒᵖ c x, ← mul_smul, ← smul_one_smul S.Aᵐᵒᵖ c (op a • x), ← mul_smul]
  congr 1; rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- Rows `x : ι → N.M` cut by the idempotents `T.f i`. -/
def sub : Submodule k (ι → N.M) where
  carrier := {x | ∀ i, op (T.f i) • x i = x i}
  add_mem' hx hy i := by simp only [Pi.add_apply, smul_add, hx i, hy i]
  zero_mem' i := smul_zero _
  smul_mem' c x hx i := by simp only [Pi.smul_apply, smul_comm' N, hx i]

/-- Degree-`p` rows: entry `i` lies in `N.grading (p + T.deg i)`. -/
def gr (p : ℤ) : Submodule k (sub T N) where
  carrier := {x | ∀ i, (x : ι → N.M) i ∈ N.grading (p + T.deg i)}
  add_mem' hx hy i := Submodule.add_mem _ (hx i) (hy i)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ hx i := Submodule.smul_mem _ c (hx i)

/-- Single-entry row at index `i`. -/
def single (i : ι) (y : N.M) : sub T N :=
  ⟨Pi.single i (op (T.f i) • y), fun j ↦ by
    by_cases h : j = i
    · subst h; simp only [Pi.single_eq_same, ← mul_smul, ← op_mul, T.f_idem]
    · simp only [Pi.single_eq_of_ne h, smul_zero]⟩

lemma single_mem (i : ι) {q : ℤ} {y : N.M} (hy : y ∈ N.grading q) :
    single T N i y ∈ gr T N (q - T.deg i) := fun j ↦ by
  by_cases h : j = i
  · subst h
    change (Pi.single j (op (T.f j) • y) : ι → N.M) j ∈ N.grading (q - T.deg j + T.deg j)
    rw [Pi.single_eq_same, sub_add_cancel]
    simpa using N.smul_mem q 0 y (T.f j) hy (T.f_mem j)
  · change (Pi.single i (op (T.f i) • y) : ι → N.M) j ∈ _
    rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _

lemma isInternal_gr : DirectSum.IsInternal (gr T N) := by
  classical
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s z hz hsum n hn
    apply Subtype.ext; funext i
    have hsum' : ∑ m ∈ s, ((z m : sub T N) : ι → N.M) i = 0 := by
      have := congrArg (fun w : sub T N ↦ (w : ι → N.M) i) hsum
      simpa [Finset.sum_apply] using this
    have hind := (DirectSum.Decomposition.isInternal N.grading).submodule_iSupIndep
    have h1 := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind
      (s.image (· + T.deg i)) (fun q ↦ ((z (q - T.deg i) : sub T N) : ι → N.M) i)
      (fun q hq ↦ by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
        simpa using hz m hm i)
      (by
        rw [Finset.sum_image (fun a _ b _ h ↦ by simpa using h)]
        simpa using hsum')
      (n + T.deg i) (Finset.mem_image_of_mem _ hn)
    simpa using h1
  · rw [eq_top_iff]; rintro x -
    have hx : x = ∑ i, ∑ q ∈ (DirectSum.decompose N.grading ((x : ι → N.M) i)).support,
        single T N i (DirectSum.decompose N.grading ((x : ι → N.M) i) q) := by
      apply Subtype.ext; funext j
      simp only [Submodule.coe_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · simp only [single, Pi.single_eq_same, ← Finset.smul_sum]
        rw [DirectSum.sum_support_decompose N.grading]; exact (x.2 j).symm
      · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [single, Pi.single_eq_of_ne' hb]
      · simp
    rw [hx]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun q _ ↦
      Submodule.mem_iSup_of_mem (q - T.deg i) (single_mem T N i (SetLike.coe_mem _))

/-- Differential on degree-`p` rows (for a zero-differential target `N`):
`(d x) i = -(-1)^p • ∑ j, op (T.δ j i) • x j`. -/
def dGr (p : ℤ) : gr T N p →ₗ[k] sub T N where
  toFun x := ⟨fun i ↦ -((p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x.1 : ι → N.M) j), fun i ↦ by
    rw [smul_neg, smul_comm (op (T.f i)) (p.negOnePow : ℤ), Finset.smul_sum]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_smul, ← op_mul, T.δ_right]⟩
  map_add' x y := Subtype.ext (funext fun i ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, smul_add, Finset.sum_add_distrib, neg_add])
  map_smul' c x := Subtype.ext (funext fun i ↦ by
    simp only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply, smul_neg]
    congr 1
    calc (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (c • (x.1 : ι → N.M) j)
        = (p.negOnePow : ℤ) • ∑ j, c • (op (T.δ j i) • (x.1 : ι → N.M) j) := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ smul_comm' N c _ _
      _ = c • (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x.1 : ι → N.M) j := by
          rw [← Finset.smul_sum, smul_comm])

/-- Total differential assembled from `dGr`. -/
def dLin : sub T N →ₗ[k] sub T N :=
  letI := (isInternal_gr T N).chooseDecomposition
  (DirectSum.toModule k ℤ (sub T N) (dGr T N)).comp
    (DirectSum.decomposeLinearEquiv (gr T N)).toLinearMap

lemma dLin_of_mem {p : ℤ} {x : sub T N} (hx : x ∈ gr T N p) (i : ι) :
    (dLin T N x : ι → N.M) i = -((p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x : ι → N.M) j) := by
  let _ := (isInternal_gr T N).chooseDecomposition
  have h : dLin T N x = dGr T N p ⟨x, hx⟩ := by
    change DirectSum.toModule k ℤ (sub T N) (dGr T N) (DirectSum.decompose (gr T N) x) = _
    rw [DirectSum.decompose_of_mem (gr T N) hx]
    exact DirectSum.toModule_lof k p _
  rw [h]; rfl

lemma dLin_mem (p : ℤ) (x : sub T N) (hx : x ∈ gr T N p) : dLin T N x ∈ gr T N (p + 1) := fun i ↦ by
  rw [dLin_of_mem T N hx]
  refine Submodule.neg_mem _ (Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun j _ ↦ ?_))
  have hm := N.smul_mem _ _ _ _ (hx j) (T.δ_mem j i)
  convert hm using 2; ring

lemma d_smul_zero_of_d_eq_zero (hNd : N.d = 0) {s : S.A} {y : N.M} :
    op (S.d s) • y = 0 := by
  induction y using DirectSum.Decomposition.inductionOn N.grading with
  | zero => simp
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  | @homogeneous m y =>
    induction s using DirectSum.Decomposition.inductionOn S.grading with
    | zero => simp
    | add u v hu hv => rw [map_add, MulOpposite.op_add, add_smul, hu, hv, add_zero]
    | @homogeneous q s =>
      have hl := N.leibniz m q y.1 s.1 y.2 s.2
      rw [hNd, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero, zero_add] at hl
      have h2 := congrArg ((m.negOnePow : ℤ) • ·) hl.symm
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, smul_zero] at h2
      exact h2

lemma dLin_dLin_of_mem (hNd : N.d = 0) {p : ℤ} {x : sub T N} (hx : x ∈ gr T N p) :
    dLin T N (dLin T N x) = 0 := by
  apply Subtype.ext; funext l
  rw [dLin_of_mem T N (dLin_mem T N p x hx)]
  simp only [dLin_of_mem T N hx, smul_neg, Finset.sum_neg_distrib, smul_neg, neg_neg]
  change _ = (0 : N.M)
  rw [Int.negOnePow_succ, Units.val_neg, neg_smul, neg_eq_zero]
  have : ∑ i, op (T.δ i l) • (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x : ι → N.M) j = 0 := by
    calc _ = (p.negOnePow : ℤ) • ∑ j, ∑ i, op (T.δ j i * T.δ i l) • (x : ι → N.M) j := by
          have ht : ∀ i, op (T.δ i l) • (p.negOnePow : ℤ) • ∑ j, op (T.δ j i) • (x : ι → N.M) j =
              ∑ j, (p.negOnePow : ℤ) • op (T.δ j i * T.δ i l) • (x : ι → N.M) j := fun i ↦ by
            rw [smul_comm (op (T.δ i l)) (p.negOnePow : ℤ), Finset.smul_sum, Finset.smul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_smul, ← MulOpposite.op_mul]
          rw [Finset.sum_congr rfl (fun i _ ↦ ht i), Finset.sum_comm]
          simp only [Finset.smul_sum]
      _ = (p.negOnePow : ℤ) • ∑ j, op (∑ i, T.δ j i * T.δ i l) • (x : ι → N.M) j := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.op_sum, Finset.sum_smul]
      _ = (p.negOnePow : ℤ) • ∑ j, -(TwistCol.sgn T j • (op (S.d (T.δ j l)) • (x : ι → N.M) j)) := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmc := eq_neg_of_add_eq_zero_left (T.mc j l)
          rw [hmc, MulOpposite.op_neg, neg_smul, MulOpposite.op_smul, smul_assoc]
      _ = 0 := by simp [d_smul_zero_of_d_eq_zero N hNd]
  rw [this, smul_zero]

/-- Right `B`-module structure via `φ : B.Hom (TwistEnd.dga T)`. -/
@[instance_reducible]
def actModule {B : DifferentialGradedAlgebra.{0, 0} k} (φ : B.Hom (TwistEnd.dga T)) :
    Module B.Aᵐᵒᵖ (sub T N) where
  smul b x := ⟨fun i ↦ ∑ j, op (TwistEnd.val T (φ.toAlgebraHom b.unop) j i) • (x : ι → N.M) j,
    fun i ↦ by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_smul, ← op_mul, ((φ.toAlgebraHom b.unop).cut j i).2]⟩
  one_smul x := Subtype.ext (funext fun i ↦ by
    change ∑ j, op (TwistEnd.val T (φ.toAlgebraHom 1) j i) • (x : ι → N.M) j = _
    rw [map_one]
    change ∑ j, op (Matrix.diagonal T.f j i) • (x : ι → N.M) j = _
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by rw [Matrix.diagonal_apply_ne _ hj, op_zero, zero_smul]) (by simp),
      Matrix.diagonal_apply_eq, x.2 i])
  mul_smul a b x := Subtype.ext (funext fun i ↦ by
    change ∑ j, op (TwistEnd.val T (φ.toAlgebraHom (b.unop * a.unop)) j i) • (x : ι → N.M) j =
      ∑ l, op (TwistEnd.val T (φ.toAlgebraHom a.unop) l i) •
        ∑ j, op (TwistEnd.val T (φ.toAlgebraHom b.unop) j l) • (x : ι → N.M) j
    rw [map_mul]
    change ∑ j, op (∑ l, TwistEnd.val T (φ.toAlgebraHom b.unop) j l *
        TwistEnd.val T (φ.toAlgebraHom a.unop) l i) • (x : ι → N.M) j = _
    simp only [Finset.op_sum, Finset.sum_smul, op_mul, mul_smul, Finset.smul_sum]
    exact Finset.sum_comm)
  smul_zero b := Subtype.ext (funext fun i ↦ by
    change ∑ j : ι, op (TwistEnd.val T (φ.toAlgebraHom b.unop) j i) • (0 : N.M) = 0; simp)
  smul_add b x y := Subtype.ext (funext fun i ↦ by
    change ∑ j : ι, op (TwistEnd.val T (φ.toAlgebraHom b.unop) j i) • ((x : ι → N.M) j + (y : ι → N.M) j) = _
    simp only [smul_add, Finset.sum_add_distrib]; rfl)
  add_smul a b x := Subtype.ext (funext fun i ↦ by
    change ∑ j, op (TwistEnd.val T (φ.toAlgebraHom (a.unop + b.unop)) j i) • (x : ι → N.M) j =
      (∑ j, op (TwistEnd.val T (φ.toAlgebraHom a.unop) j i) • (x : ι → N.M) j) +
      (∑ j, op (TwistEnd.val T (φ.toAlgebraHom b.unop) j i) • (x : ι → N.M) j)
    rw [map_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show TwistEnd.val T (φ.toAlgebraHom a.unop + φ.toAlgebraHom b.unop) j i =
        TwistEnd.val T (φ.toAlgebraHom a.unop) j i + TwistEnd.val T (φ.toAlgebraHom b.unop) j i from rfl,
      MulOpposite.op_add, add_smul])
  zero_smul x := Subtype.ext (funext fun i ↦ by
    change ∑ j, op (TwistEnd.val T (φ.toAlgebraHom (0 : B.A)) j i) • (x : ι → N.M) j = _
    rw [map_zero]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [show TwistEnd.val T (0 : TwistEnd.Mat T) j i = 0 from rfl, op_zero, zero_smul])

/-- Right DG `B`-module of twisted rows into a zero-differential right DG `S`-module `N`. -/
def module {B : DifferentialGradedAlgebra.{0, 0} k} (φ : B.Hom (TwistEnd.dga T))
    (hNd : N.d = 0) : DifferentialGradedModule.{0, 0, 0} B :=
  letI := actModule T N φ
  haveI : IsScalarTower k B.Aᵐᵒᵖ (sub T N) := ⟨fun c b x ↦ Subtype.ext (funext fun i ↦ by
      change ∑ j, op (TwistEnd.val T (φ.toAlgebraHom (c • b.unop)) j i) • (x : ι → N.M) j =
        c • ∑ j, op (TwistEnd.val T (φ.toAlgebraHom b.unop) j i) • (x : ι → N.M) j
      rw [map_smul, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show TwistEnd.val T (c • φ.toAlgebraHom b.unop) j i = c • TwistEnd.val T (φ.toAlgebraHom b.unop) j i from rfl,
        MulOpposite.op_smul, smul_assoc])⟩
  letI := (isInternal_gr T N).chooseDecomposition
  { M := sub T N
    grading := gr T N
    smul_mem := fun p m x b hx hb i ↦ Submodule.sum_mem _ fun j _ ↦ by
      have hm := N.smul_mem (p + T.deg j) (m + T.deg i - T.deg j) ((x : ι → N.M) j)
        (TwistEnd.val T (φ.toAlgebraHom b) j i) (hx j) (φ.map_grading m b hb j i)
      have hd : p + T.deg j + (m + T.deg i - T.deg j) = p + m + T.deg i := by ring
      exact hd ▸ hm
    d := dLin T N
    d_comp_d := LinearMap.ext fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn (gr T N) with
      | zero => simp
      | add a b ha hb => change dLin T N (dLin T N (a + b)) = 0; rw [map_add, map_add]; change dLin T N (dLin T N a) = 0 at ha; change dLin T N (dLin T N b) = 0 at hb; rw [ha, hb, add_zero]
      | homogeneous x => exact dLin_dLin_of_mem T N hNd x.2
    d_mem := dLin_mem T N
    leibniz := fun p m x b hx hb ↦ by
      apply Subtype.ext; funext l
      have hxb : op b • x ∈ gr T N (p + m) := fun i ↦ Submodule.sum_mem _ fun j _ ↦ by
        have hm := N.smul_mem (p + T.deg j) (m + T.deg i - T.deg j) ((x : ι → N.M) j)
          (TwistEnd.val T (φ.toAlgebraHom b) j i) (hx j) (φ.map_grading m b hb j i)
        have hd : p + T.deg j + (m + T.deg i - T.deg j) = p + m + T.deg i := by ring
        exact hd ▸ hm
      rw [dLin_of_mem T N hxb]
      change -(((p + m).negOnePow : ℤ) • ∑ i, op (T.δ i l) • ∑ j,
          op (TwistEnd.val T (φ.toAlgebraHom b) j i) • (x : ι → N.M) j) =
        (∑ i, op (TwistEnd.val T (φ.toAlgebraHom b) i l) • (dLin T N x : ι → N.M) i) +
        (p.negOnePow : ℤ) • ∑ j, op (TwistEnd.val T (φ.toAlgebraHom (B.d b)) j l) • (x : ι → N.M) j
      have hdφ : ∀ j l, TwistEnd.val T (φ.toAlgebraHom (B.d b)) j l =
          ∑ i, T.δ j i * TwistEnd.val T (φ.toAlgebraHom b) i l +
            TwistCol.sgn T j • S.d (TwistEnd.val T (φ.toAlgebraHom b) j l) -
            (m.negOnePow : ℤ) • ∑ i, TwistEnd.val T (φ.toAlgebraHom b) j i * T.δ i l := by
        intro j l
        have hmd : φ.toAlgebraHom (B.d b) = TwistEnd.dLin T (φ.toAlgebraHom b) := φ.map_d b
        rw [hmd]
        exact TwistEnd.val_dLin_homog T (φ.map_grading m b hb) j l
      simp only [dLin_of_mem T N hx, hdφ, smul_neg, Finset.sum_neg_distrib,
        MulOpposite.op_sub, sub_smul, MulOpposite.op_add, add_smul,
        MulOpposite.op_smul, Finset.op_sum, Finset.sum_smul, MulOpposite.op_mul, mul_smul,
        smul_assoc, d_smul_zero_of_d_eq_zero N hNd,
        Finset.smul_sum, smul_zero, add_zero, smul_add, smul_sub, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      have h1 : (∑ x_1, ∑ x_2, ((p + m).negOnePow : ℤ) • op (T.δ x_1 l) •
            op (TwistEnd.val T (φ.toAlgebraHom b) x_2 x_1) • (x : ι → N.M) x_2) =
          ∑ x_1, ∑ x_2, (p.negOnePow : ℤ) • (m.negOnePow : ℤ) • op (T.δ x_2 l) •
            op (TwistEnd.val T (φ.toAlgebraHom b) x_1 x_2) • (x : ι → N.M) x_1 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Int.negOnePow_add, Units.val_mul, mul_smul]
      have h2 : (∑ i, ∑ j, op (TwistEnd.val T (φ.toAlgebraHom b) i l) •
            (p.negOnePow : ℤ) • op (T.δ j i) • (x : ι → N.M) j) =
          ∑ j, ∑ i, (p.negOnePow : ℤ) • op (TwistEnd.val T (φ.toAlgebraHom b) i l) •
            op (T.δ j i) • (x : ι → N.M) j := by
        refine (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          smul_comm (op (TwistEnd.val T (φ.toAlgebraHom b) i l)) (p.negOnePow : ℤ) _).trans
            Finset.sum_comm
      rw [h1, h2]; abel }

/-- Entry accessor for an element of `TwistRow.module`. -/
abbrev ent {B : DifferentialGradedAlgebra.{0, 0} k} {φ : B.Hom (TwistEnd.dga T)} {hNd : N.d = 0}
    (x : (TwistRow.module T N φ hNd).M) : ι → N.M := (show sub T N from x).1

/-- `TwistRow.module T φ N` presents `Hom^•_S(TwistEnd.bimodule T φ, N)`. -/
def homData {B : DifferentialGradedAlgebra.{0, 0} k} (φ : B.Hom (TwistEnd.dga T))
    (hNd : N.d = 0) :
    HomModuleData B S (TwistEnd.bimodule T φ).rightModule N (TwistEnd.bimodule T φ).leftAction where
  module := TwistRow.module T N φ hNd
  homogeneousEquiv p :=
    { toFun := fun x ↦
        ⟨{ toFun := fun y ↦ ∑ i, op (TwistCol.ent T y i) • ent T N x.1 i
           map_add' := fun a b ↦ by
             change ∑ i, op (TwistCol.ent T a i + TwistCol.ent T b i) • _ = _
             simp only [MulOpposite.op_add, add_smul, Finset.sum_add_distrib]
           map_smul' := fun c a ↦ by
             change ∑ i, op (c • TwistCol.ent T a i) • _ = _
             simp only [MulOpposite.op_smul, smul_assoc, Finset.smul_sum]; rfl },
         fun q y hy ↦ Submodule.sum_mem _ fun i _ ↦ by
           have hm := N.smul_mem (p + T.deg i) (q - T.deg i) (ent T N x.1 i)
             (TwistCol.ent T y i) (x.2 i) (hy i)
           have hd : p + T.deg i + (q - T.deg i) = q + p := by ring
           exact hd ▸ hm,
         fun s y ↦ by
           change ∑ i, op (TwistCol.ent T (op s • y) i) • ent T N x.1 i =
             op s • ∑ i, op (TwistCol.ent T y i) • ent T N x.1 i
           rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
           rw [TwistCol.ent_smul, MulOpposite.op_mul, mul_smul]⟩
      invFun := fun f ↦
        ⟨(⟨fun i ↦ f.val (TwistCol.gen T i), fun i ↦ by
          rw [← f.property.2]; exact congrArg f.val ((TwistCol.basis T).gen_f i)⟩ : sub T N),
         fun i ↦ by
           have hm := f.property.1 (T.deg i) _ ((TwistCol.basis T).gen_mem i)
           rwa [add_comm] at hm⟩
      map_add' := fun a b ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        change ∑ i, op (TwistCol.ent T y i) • (ent T N a.1 i + ent T N b.1 i) = _
        simp only [smul_add, Finset.sum_add_distrib]; rfl)
      map_smul' := fun c a ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        change ∑ i : ι, op (TwistCol.ent T y i) • (c • ent T N a.1 i) =
          c • ∑ i : ι, op (TwistCol.ent T y i) • ent T N a.1 i
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm' N c _ _)
      left_inv := fun x ↦ Subtype.ext (Subtype.ext (funext fun i ↦ by
        change ∑ j, op (TwistCol.ent T (TwistCol.gen T i) j) • ent T N x.1 j = _
        rw [TwistCol.ent_gen, Finset.sum_eq_single i
          (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, op_zero, zero_smul]) (by simp),
          Pi.single_eq_same, (show sub T N from x.1).2 i]))
      right_inv := fun f ↦ Subtype.ext (LinearMap.ext fun y ↦ by
        conv_rhs => rw [← (TwistCol.basis T).expand y]
        change ∑ i, op (TwistCol.ent T y i) • f.val (TwistCol.gen T i) =
          f.val (∑ i, op (TwistCol.ent T y i) • TwistCol.gen T i)
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ (f.property.2 _ _).symm) }
  map_d p x := by
    apply Subtype.ext; apply LinearMap.ext; intro y
    conv_lhs => rw [← (TwistCol.basis T).expand y]
    conv_rhs => rw [← (TwistCol.basis T).expand y]
    let g1 := (homogeneousMapDifferential S (M := N) (L := (TwistEnd.bimodule T φ).rightModule) (n := p))
    rw [map_sum, map_sum]
    have hlinL : ∀ i, ∀ r : S.A,
        (∑ j, op (TwistCol.ent T (op r • TwistCol.gen T i) j) • (dLin T N x.1 : ι → N.M) j) =
          op r • (dLin T N x.1 : ι → N.M) i := fun i r ↦ by
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_of_ne hj, zero_mul, op_zero, zero_smul]) (by simp),
        TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same, MulOpposite.op_mul, mul_smul, (dLin T N x.1).2 i]
    have hlinR : ∀ (f : HomogeneousMap S (TwistCol.module T) N (p + 1)) (i : ι) (r : S.A),
        f.val (op r • TwistCol.gen T i) = op r • f.val (TwistCol.gen T i) := fun f _ r ↦ f.property.2 r _
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ∑ j, op (TwistCol.ent T (op (TwistCol.ent T y i) • TwistCol.gen T i) j) •
        (dLin T N x.1 : ι → N.M) j = (g1 _).val (op (TwistCol.ent T y i) • TwistCol.gen T i)
    rw [hlinL, (g1 _).property.2]; congr 1
    rw [dLin_of_mem T N x.2, homogeneousMapDifferential_val]
    simp only [g1, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hNd,
      LinearMap.zero_apply, zero_sub, ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul]
    congr 1; congr 1
    change ∑ j, op (T.δ j i) • ent T N x.1 j =
      ∑ l, op (TwistCol.ent T ((TwistCol.module T).d (TwistCol.gen T i)) l) • ent T N x.1 l
    rw [TwistCol.d_gen, TwistCol.ent_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun l _ hl ↦ by rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_of_ne hl.symm, zero_mul]) (by simp),
      TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same, T.δ_left]
  map_smul p m q x a y := by
    have hact : (((TwistEnd.bimodule T φ).leftAction.val.action m a).v q (q + m) (by omega) y :
        (TwistEnd.bimodule T φ).rightModule.grading (q + m)).1 =
        TwistEnd.mulVec T (φ.toAlgebraHom a.1) y.1 := by
      dsimp only [TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
    rw [hact]
    change ∑ i, op (TwistCol.ent T y.1 i) • (∑ j, op (TwistEnd.val T (φ.toAlgebraHom a.1) j i) •
        ent T N x.1 j) =
      ∑ j, op (∑ i, TwistEnd.val T (φ.toAlgebraHom a.1) j i * TwistCol.ent T y.1 i) •
        ent T N x.1 j
    simp only [Finset.smul_sum, Finset.op_sum, Finset.sum_smul, MulOpposite.op_mul, mul_smul]
    exact Finset.sum_comm

/-- Canonical isomorphism between `TwistRow.module T φ N` and
`(homPresentation (TwistEnd.bimodule T φ) N).module`. -/
def homIso {B : DifferentialGradedAlgebra.{0, 0} k} (φ : B.Hom (TwistEnd.dga T))
    (hNd : N.d = 0) :
    TwistRow.module T N φ hNd ≅ (homPresentation (TwistEnd.bimodule T φ) N).module :=
  HomModuleData.compare (homData T N φ hNd) (homPresentation (TwistEnd.bimodule T φ) N)

end TwistRow

/-- The restricted successor `(p1Alg, p1LocU)`-bimodule along `p1LocVHom`. -/
abbrev p1SuccBaseBim (R : Type) [CommRing R] (withPin : Bool) :
    Bimodule (p1Alg R withPin) (p1LocU R withPin) :=
  TwistEnd.bimodule (p1SuccDataU R withPin) (p1SuccBaseHom R withPin (p1SuccNu R withPin))

/-- Concrete row-module presentation of `Hom_{p1LocU}(p1SuccBaseBim, graphLocU R withPin n)`. -/
abbrev succRow (R : Type) [CommRing R] (withPin : Bool) (n : ℕ) :
    DifferentialGradedModule.{0, 0, 0} (p1Alg R withPin) :=
  TwistRow.module (p1SuccDataU R withPin) (graphLocU R withPin n)
    (p1SuccBaseHom R withPin (p1SuccNu R withPin)) (graphLocU_d R withPin n)

/-! ## Section 3: Diagonal-map differential and quasi-isomorphism criteria -/

section DiagHelpers

variable {R : Type} [CommRing R] {n : ℕ} [Quiver (Fin n)] [∀ i j : Fin n, DecidableEq (i ⟶ j)]
  (D : QuiverDGData R (n := n))
  (X Y : DifferentialGradedModule.{0, 0, 0} D.algebra)

set_option backward.isDefEq.respectTransparency false in
/-- Arrow differential when `X.d = 0` and `Y.d` is arbitrary:
`aVal (δ f) a x = Y.d (aVal f a x) + gradedSign R s • (op a • vVal f x - vVal f (op a • x) + m.negOnePow • aVal f (d a) x)`. -/
theorem aVal_d' {s m : ℤ} (hXd : X.d = 0) (f : DiagHom D X Y s) (a : pathAlgebra R (Fin n))
    {x : X.M} (hx : x ∈ X.grading m) :
    letI : Module (pathAlgebra R (Fin n))ᵐᵒᵖ X.M := X.rmodule
    letI : Module (pathAlgebra R (Fin n))ᵐᵒᵖ Y.M := Y.rmodule
    aVal D X Y (homogeneousMapDifferential D.algebra f) a x =
      Y.d (aVal D X Y f a x) +
        DifferentialGraded.gradedSign R s •
          (op a • vVal D X Y f x - vVal D X Y f (op a • x) +
            m.negOnePow • aVal D X Y f (D.algebra.d a) x) := by
  let : Module (pathAlgebra R (Fin n))ᵐᵒᵖ X.M := X.rmodule
  let : Module (pathAlgebra R (Fin n))ᵐᵒᵖ Y.M := Y.rmodule
  let XB := D.diagonalBimoduleOfRight X
  rw [aVal_apply, homogeneousMapDifferential_val]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  have hdx : XB.differential x = 0 := by change X.d x = 0; rw [hXd]; rfl
  rw [D.d_coneArrowInput_of_mem XB hx a, hdx]
  have h0 : D.tensorArrowGenerator XB 0 a = 0 := by
    unfold QuiverDGData.tensorArrowGenerator; rw [BalancedTensorProduct.zero_tmul]
  rw [h0, neg_zero, zero_sub]
  have hsplit : ∀ (v : DGBimoduleCat.tensorObj XB D.diagonalVertex)
      (u : DGBimoduleCat.tensorObj XB D.diagonalArrow),
      f.val (v, -u) = f.val (v, 0) - f.val (0, u) := fun v u ↦ by
    rw [← map_sub]; congr 1; exact Prod.ext (sub_zero v).symm (zero_sub u).symm
  rw [hsplit, D.tensorDiagonalBoundary_generator XB x a]
  have hsub : (D.tensorVertexGenerator XB (op a • x) -
      D.tensorRightAction XB D.diagonalVertex (op a) (D.tensorVertexGenerator XB x),
      (0 : DGBimoduleCat.tensorObj XB D.diagonalArrow)) =
      D.coneVertexInput XB (op a • x) -
      (D.rightDiagonalResolution X).rmodule.smul (op a) (D.coneVertexInput XB x) := by
    apply Prod.ext
    · rfl
    · change 0 = 0 - D.tensorRightAction XB D.diagonalArrow (op a) 0
      let : Module (pathAlgebra R (Fin n))ᵐᵒᵖ (DGBimoduleCat.tensorObj XB D.diagonalArrow) :=
        (DGBimoduleCat.tensorObj XB D.diagonalArrow).moduleOp
      rw [show D.tensorRightAction XB D.diagonalArrow (op a) 0 = 0 from smul_zero (op a), sub_zero]
  rw [hsub, map_sub]
  have hf2 : f.val ((D.rightDiagonalResolution X).rmodule.smul (op a) (D.coneVertexInput XB x)) =
      op a • f.val (D.coneVertexInput XB x) := f.2.2 a _
  rw [hf2]
  have hsmul : ((0 : DGBimoduleCat.tensorObj XB D.diagonalVertex),
      m.negOnePow • D.tensorArrowGenerator XB x (D.algebra.d a)) =
      m.negOnePow • D.coneArrowInput XB (D.algebra.d a) x := by
    apply Prod.ext
    · exact (smul_zero _).symm
    · rfl
  rw [hsmul, Units.smul_def, map_zsmul, ← Units.smul_def]
  change Y.d (aVal D X Y f a x) - DifferentialGraded.gradedSign R s •
      (vVal D X Y f (op a • x) - op a • vVal D X Y f x -
        m.negOnePow • aVal D X Y f (D.algebra.d a) x) = _
  rw [sub_eq_add_neg, ← smul_neg]
  congr 2; abel

set_option backward.isDefEq.respectTransparency false in
/-- Vertex differential when `X.d = 0` and `Y.d` is arbitrary:
`vVal (δ f) x = Y.d (vVal f x)`. -/
theorem vVal_d' {s : ℤ} (hXd : X.d = 0) (f : DiagHom D X Y s) (x : X.M) :
    vVal D X Y (homogeneousMapDifferential D.algebra f) x = Y.d (vVal D X Y f x) := by
  let XB := D.diagonalBimoduleOfRight X
  rw [vVal_apply, homogeneousMapDifferential_val]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply]
  rw [D.d_coneVertexInput XB]
  have hx0 : XB.differential x = 0 := by change X.d x = 0; rw [hXd]; rfl
  rw [hx0, map_zero, map_zero, smul_zero, sub_zero]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- For a degree-0 `f : DiagHom D X Y 0` with `X.d = 0` and `Y.d ∘ vVal f = 0`, the differential
`g := δ f` satisfies `Y.d (aVal g a x) = m.negOnePow • aVal g (D.algebra.d a) x` for `x ∈ X^m`. -/
theorem aVal_d_dd {m : ℤ} (hXd : X.d = 0) (f : DiagHom D X Y 0)
    (hv : ∀ x, Y.d (vVal D X Y f x) = 0) (a : pathAlgebra R (Fin n))
    {x : X.M} (hx : x ∈ X.grading m) :
    let g := homogeneousMapDifferential D.algebra f
    Y.d (aVal D X Y g a x) = m.negOnePow • aVal D X Y g (D.algebra.d a) x := by
  let : Module (pathAlgebra R (Fin n))ᵐᵒᵖ X.M := X.rmodule
  let : Module (pathAlgebra R (Fin n))ᵐᵒᵖ Y.M := Y.rmodule
  let g := homogeneousMapDifferential D.algebra f
  have hdd : homogeneousMapDifferential D.algebra g = 0 := by
    apply Subtype.ext; apply LinearMap.ext; intro z
    rw [homogeneousMapDifferential_val, homogeneousMapDifferential_val]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub, map_smul,
      ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
      show Y.d (Y.d (f.val z)) = 0 from LinearMap.congr_fun Y.d_comp_d _,
      show (D.rightDiagonalResolution X).d ((D.rightDiagonalResolution X).d z) = 0 from
        LinearMap.congr_fun (D.rightDiagonalResolution X).d_comp_d _,
      map_zero, smul_zero, sub_zero, zero_sub]
    rw [show (0 + 1 : ℤ).negOnePow = -1 by decide, show (0 : ℤ).negOnePow = 1 by decide,
      Units.val_neg, Units.val_one, one_smul, neg_smul, one_smul, sub_neg_eq_add, neg_add_cancel]
    rfl
  have h0 := aVal_d' D X Y hXd g a hx
  rw [hdd, show aVal D X Y (0 : DiagHom D X Y 2) a x = 0 from rfl] at h0
  have hvg : ∀ z, vVal D X Y g z = 0 := fun z ↦ by rw [vVal_d' D X Y hXd f z, hv z]
  simp only [hvg, smul_zero, sub_zero, zero_add] at h0
  have hsgn : ∀ y : Y.M, DifferentialGraded.gradedSign R 1 • y = -y := fun y ↦ by
    rw [← DifferentialGraded.intCast_negOnePow, show (1 : ℤ).negOnePow = -1 by decide]
    simp
  rw [hsgn, ← sub_eq_add_neg] at h0
  exact sub_eq_zero.mp h0.symm

set_option backward.isDefEq.respectTransparency false in
/-- Promote a closed `f : DiagHom D X Y 0` to a strict right DG `D.algebra`-module morphism. -/
def homOfClosedDiagHom (hXd : X.d = 0) (f : DiagHom D X Y 0)
    (hv : ∀ x, Y.d (vVal D X Y f x) = 0)
    (ha : ∀ (i j : Fin n) (e : i ⟶ j) (x : X.M),
      aVal D X Y (homogeneousMapDifferential D.algebra f) (ofArrow e) x = 0) :
    D.rightDiagonalResolution X ⟶ Y where
  toFun := f.val
  map_smul x a := f.2.2 a x
  map_grading m x hx := by simpa only [add_zero] using f.2.1 m x hx
  map_d := by
    have hdf : homogeneousMapDifferential D.algebra f = 0 :=
      diagHom_ext D X Y
        (LinearMap.ext fun x ↦ (vVal_d' D X Y hXd f x).trans (hv x))
        (fun i j e ↦ LinearMap.ext (ha i j e))
    refine LinearMap.ext fun z ↦ ?_
    have hz := congrArg (fun g : DiagHom D X Y 1 ↦ g.val z) hdf
    rw [homogeneousMapDifferential_val] at hz
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      ← DifferentialGraded.intCast_negOnePow, Int.cast_smul_eq_zsmul,
      show (0 : ℤ).negOnePow = 1 by decide, Units.val_one, one_smul] at hz
    exact (sub_eq_zero.mp hz).symm

set_option backward.isDefEq.respectTransparency false in
/-- If `X.d = 0` and `f : D.rightDiagonalResolution X ⟶ Y` restricts along `coneVertexInput` to an
SDR inclusion `(p, h)` into `Y`, then `f` is a quasi-isomorphism. -/
theorem quasiIso_of_vVal_sdr (hXd : X.d = 0) (f : D.rightDiagonalResolution X ⟶ Y)
    (p : Y.M →ₗ[R] X.M) (h : Y.M →ₗ[R] Y.M)
    (hp_gr : ∀ m y, y ∈ Y.grading m → p y ∈ X.grading m)
    (hh_gr : ∀ m y, y ∈ Y.grading m → h y ∈ Y.grading (m - 1))
    (hp_f : ∀ x, p (f.toFun (D.coneVertexInput (D.diagonalBimoduleOfRight X) x)) = x)
    (hp_d : ∀ y, p (Y.d y) = 0)
    (hfh : ∀ y, f.toFun (D.coneVertexInput (D.diagonalBimoduleOfRight X) (p y)) +
      Y.d (h y) + h (Y.d y) = y) :
    QuasiIso ((forgetToCochainComplex D.algebra).map f) := by
  let XB := D.diagonalBimoduleOfRight X
  let aug := D.rightDiagonalAugmentation X
  have haug := isQuasiIsomorphism_of_quasiIso _ (D.rightDiagonalAugmentation_quasiIso X)
  have haug_v : ∀ x : X.M, aug.toFun (D.coneVertexInput XB x) = x := fun x ↦ by
    rw [D.coneVertexInput_apply]
    have h1 : aug.toFun (D.tensorVertexGenerator XB x, 0) =
        (DGBimoduleCat.tensorRightUnitor (isDGAlgebra_trivialGrading R) D.pathIsDG XB).hom.1
          ((D.tensorDiagonalMultiply XB) (D.tensorVertexGenerator XB x)) := by
      dsimp only [aug, QuiverDGData.rightDiagonalAugmentation]
      exact congrArg (DGBimoduleCat.tensorRightUnitor (isDGAlgebra_trivialGrading R) D.pathIsDG XB).hom.1
        (coneDescShortComplex_toFun_apply (D.tensorDiagonalSequence XB) (D.tensorVertexGenerator XB x, 0))
    refine h1.trans ?_
    dsimp only [QuiverDGData.tensorDiagonalMultiply, QuiverDGData.tensorVertexGenerator]
    have hmul : D.diagonalMultiply (spanSingletonGenerator
        (vertexTensorIdempotent R (Fin n))) =
        ULift.up (1 : pathAlgebra R (Fin n)) := by
      apply ULift.ext
      rw [QuiverDGData.diagonalMultiply, QuiverDiagonalTerms.vertexTensorDGBimoduleMul_down]
      apply (Bimodule.of (AlgHom.id R (pathAlgebra R (Fin n)))).injective
      rw [LinearEquiv.apply_symm_apply, vertexTensorMul_apply,
        coe_spanSingletonGenerator, vertexTensorIdempotent_def, Finset.sum_smul]
      simp [← map_sum, ← one_def]
    rw [DGBimoduleCat.tensorMap_tmul, DGBimoduleCat.id_apply, hmul, DGBimoduleCat.tensorRightUnitor_hom]
    exact (DGBimoduleCat.tensorRightUnitorHom_tmul (isDGAlgebra_trivialGrading R) D.pathIsDG XB x (ULift.up 1)).trans
      (by let := XB.moduleOp; exact one_smul (MulOpposite (pathAlgebra R (Fin n))) (x : XB.carrier))
  have hd_v : ∀ x : X.M, (D.rightDiagonalResolution X).d (D.coneVertexInput XB x) = 0 := fun x ↦ by
    rw [D.d_coneVertexInput XB]
    have hx0 : XB.differential x = 0 := by change X.d x = 0; rw [hXd]; rfl
    rw [hx0, map_zero]
  apply quasiIso_of_isQuasiIsomorphism
  intro m
  constructor
  · intro y hy hdy
    refine ⟨D.coneVertexInput XB (p y), D.coneVertexInput_mem' XB (hp_gr m y hy), hd_v _,
      h y, hh_gr m y hy, ?_⟩
    have := hfh y
    rw [hdy, map_zero, add_zero] at this
    exact eq_sub_of_add_eq' this
  · rintro z hz hdz ⟨y, hy, hdy⟩
    have hpy : p (Y.d y) = 0 := hp_d y
    have haug_z : aug.toFun z = 0 := by
      have hfz : p (f.toFun z) = 0 := by rw [← hdy, hpy]
      have hdz' : aug.toFun z ∈ X.grading m := aug.map_grading m z hz
      obtain ⟨w, hw, hdw⟩ := (haug m).2 (z - D.coneVertexInput XB (aug.toFun z))
        (Submodule.sub_mem _ hz (D.coneVertexInput_mem' XB hdz'))
        (by rw [map_sub, hdz, hd_v, sub_self])
        ⟨0, Submodule.zero_mem _, by rw [map_zero, map_sub, haug_v, sub_self]⟩
      have hfdw : f.toFun z - f.toFun (D.coneVertexInput XB (aug.toFun z)) = Y.d (f.toFun w) := by
        rw [← map_sub, ← hdw]
        exact LinearMap.congr_fun f.map_d w
      have h3 := congrArg p hfdw
      rw [map_sub, hfz, zero_sub, hp_f, hp_d, neg_eq_zero] at h3
      exact h3
    exact (haug m).2 z hz hdz ⟨0, Submodule.zero_mem _, by rw [map_zero, haug_z]⟩

end DiagHelpers

/-! ## Section 4: Row coordinates and vertex-wise SDR between `L_{n+1}` and `succRow R false n` -/

section SuccSDR

set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R]

private lemma graphRaw_labelEnd_eq_zero' (n : ℕ) (l : P1Label)
    (h0 : ∀ h : l.deg = 0, graphAct00 R n l h = 0 ∧ graphAct11 R n l h = 0)
    (h1 : ∀ h : l.deg = -1, graphAct10 R n l h = 0) :
    (graphRaw R n).labelEnd l = 0 := by
  apply LinearMap.ext; intro x; funext w
  by_cases hw : w = l.src
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]
    split_ifs with hd0 hd1
    · obtain ⟨ha, hb⟩ := h0 hd0
      change ((graphAct00 R n l hd0) _, (graphAct11 R n l hd0) _) = 0
      rw [ha, hb]; rfl
    · change ((graphAct10 R n l hd1) _, 0) = 0
      rw [h1 hd1]; rfl
    · rfl
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

/-- Raw carrier element supported at vertex `v` in degree 0 and degree 1. -/
private def rawAt {n : ℕ} (v : Fin 8) (a0 : Fin (graphDim0 n v) → R)
    (a1 : Fin (graphDim1 n v) → R) : (graphRaw R n).Carrier :=
  fun w ↦ if h : w = v then h ▸ (a0, a1) else 0

private lemma rawAt_projV {n : ℕ} (v : Fin 8) (a0 : Fin (graphDim0 n v) → R)
    (a1 : Fin (graphDim1 n v) → R) :
    (graphRaw R n).projV v (rawAt R v a0 a1) = rawAt R v a0 a1 := by
  funext w; by_cases h : w = v
  · subst h; exact (graphRaw R n).projV_apply_self w _
  · exact ((graphRaw R n).projV_apply_ne h _).trans (by simp [rawAt, h])

/-- Construct a row in `succRow R withPin n` from its per-generator `(deg0, deg1)` coordinates. -/
private def mkRow {withPin : Bool} {n : ℕ}
    (f0 : ∀ i : SuccIdx, Fin (graphDim0 n i.base) → R)
    (f1 : ∀ i : SuccIdx, Fin (graphDim1 n i.base) → R) : (succRow R withPin n).M :=
  (⟨fun i ↦ rawAt R i.base (f0 i) (f1 i), fun i ↦ by
    change (graphLocU R withPin n).rmodule.smul
      (op ((p1LocUHom R withPin).toAlgebraHom (eP1 (withPin := withPin) R i.base))) _ = _
    rw [graphLocU_smul_incl, eP1, (graphRaw R n).action_vertexIdempotent]
    exact rawAt_projV R i.base (f0 i) (f1 i)⟩ :
    TwistRow.sub (p1SuccDataU R withPin) (graphLocU R withPin n))

/-- Degree-0 coordinate of entry `i` of a row `x : (succRow R withPin n).M`. -/
private def r0 {R : Type} [CommRing R] {withPin : Bool} {n : ℕ}
    (x : (succRow R withPin n).M) (i : SuccIdx) : Fin (graphDim0 n i.base) → R :=
  (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i i.base).1

/-- Degree-1 coordinate of entry `i` of a row `x : (succRow R withPin n).M`. -/
private def r1 {R : Type} [CommRing R] {withPin : Bool} {n : ℕ}
    (x : (succRow R withPin n).M) (i : SuccIdx) : Fin (graphDim1 n i.base) → R :=
  (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i i.base).2

private lemma r0_mkRow {withPin : Bool} {n : ℕ} (f0 f1) (i : SuccIdx) :
    r0 (mkRow (withPin := withPin) (n := n) R f0 f1) i = f0 i := by
  simp [r0, mkRow, TwistRow.ent, rawAt]

private lemma r1_mkRow {withPin : Bool} {n : ℕ} (f0 f1) (i : SuccIdx) :
    r1 (mkRow (withPin := withPin) (n := n) R f0 f1) i = f1 i := by
  simp [r1, mkRow, TwistRow.ent, rawAt]

private lemma r0_zero {withPin : Bool} {n : ℕ} (i : SuccIdx) :
    r0 (0 : (succRow R withPin n).M) i = 0 := rfl
private lemma r1_zero {withPin : Bool} {n : ℕ} (i : SuccIdx) :
    r1 (0 : (succRow R withPin n).M) i = 0 := rfl
private lemma r0_add {withPin : Bool} {n : ℕ} (x y : (succRow R withPin n).M) (i : SuccIdx) :
    r0 (x + y) i = r0 x i + r0 y i := rfl
private lemma r1_add {withPin : Bool} {n : ℕ} (x y : (succRow R withPin n).M) (i : SuccIdx) :
    r1 (x + y) i = r1 x i + r1 y i := rfl
private lemma r0_sub {withPin : Bool} {n : ℕ} (x y : (succRow R withPin n).M) (i : SuccIdx) :
    r0 (x - y) i = r0 x i - r0 y i := rfl
private lemma r1_sub {withPin : Bool} {n : ℕ} (x y : (succRow R withPin n).M) (i : SuccIdx) :
    r1 (x - y) i = r1 x i - r1 y i := rfl
private lemma r0_neg {withPin : Bool} {n : ℕ} (x : (succRow R withPin n).M) (i : SuccIdx) :
    r0 (-x) i = -r0 x i := rfl
private lemma r1_neg {withPin : Bool} {n : ℕ} (x : (succRow R withPin n).M) (i : SuccIdx) :
    r1 (-x) i = -r1 x i := rfl
private lemma r0_smul {withPin : Bool} {n : ℕ} (c : R) (x : (succRow R withPin n).M) (i : SuccIdx) :
    r0 (c • x) i = c • r0 x i := rfl
private lemma r1_smul {withPin : Bool} {n : ℕ} (c : R) (x : (succRow R withPin n).M) (i : SuccIdx) :
    r1 (c • x) i = c • r1 x i := rfl
private lemma r0_zsmul {withPin : Bool} {n : ℕ} (c : ℤ) (x : (succRow R withPin n).M) (i : SuccIdx) :
    r0 (c • x) i = c • r0 x i := rfl
private lemma r1_zsmul {withPin : Bool} {n : ℕ} (c : ℤ) (x : (succRow R withPin n).M) (i : SuccIdx) :
    r1 (c • x) i = c • r1 x i := rfl

private lemma row_ent_eq_rawAt {withPin : Bool} {n : ℕ} (x : (succRow R withPin n).M) (i : SuccIdx) :
    TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i = rawAt R i.base (r0 x i) (r1 x i) := by
  have hcut := (show TwistRow.sub (p1SuccDataU R withPin) (graphLocU R withPin n) from x).2 i
  change (graphLocU R withPin n).rmodule.smul
    (op ((p1LocUHom R withPin).toAlgebraHom (eP1 (withPin := withPin) R i.base))) _ = _ at hcut
  rw [graphLocU_smul_incl, eP1, (graphRaw R n).action_vertexIdempotent] at hcut
  have hcut' : (graphRaw R n).projV i.base
      (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i) =
      TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i := hcut
  rw [← hcut']; funext w
  by_cases hw : w = i.base
  · subst hw; rw [(graphRaw R n).projV_apply_self i.base _]
    simp [rawAt, r0, r1]
  · rw [(graphRaw R n).projV_apply_ne hw _]
    simp [rawAt, hw]

private lemma row_ext {withPin : Bool} {n : ℕ} {x y : (succRow R withPin n).M}
    (h0 : ∀ i, r0 x i = r0 y i) (h1 : ∀ i, r1 x i = r1 y i) : x = y := by
  apply Subtype.ext; funext i
  change TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i =
    TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) y i
  rw [row_ent_eq_rawAt, row_ent_eq_rawAt, h0 i, h1 i]

private lemma row_eq_mkRow {withPin : Bool} {n : ℕ} (x : (succRow R withPin n).M) :
    x = mkRow R (r0 x) (r1 x) :=
  row_ext R (fun i ↦ (r0_mkRow R _ _ i).symm) (fun i ↦ (r1_mkRow R _ _ i).symm)

private lemma mem_succRow_grading_iff {withPin : Bool} {n : ℕ} {p : ℤ}
    {x : (succRow R withPin n).M} :
    x ∈ (succRow R withPin n).grading p ↔
      ∀ i : SuccIdx, (p + i.deg ≠ 0 → r0 x i = 0) ∧ (p + i.deg ≠ 1 → r1 x i = 0) := by
  constructor
  · intro hx i
    have hi : TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i ∈
        (graphRaw R n).degSub (p + i.deg) := hx i
    by_cases h0 : p + i.deg = 0
    · rw [h0] at hi
      exact ⟨fun hc ↦ (hc h0).elim, fun _ ↦ hi i.base⟩
    · by_cases h1 : p + i.deg = 1
      · rw [h1] at hi
        exact ⟨fun _ ↦ by
          simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
            AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at hi
          exact hi i.base, fun hc ↦ (hc h1).elim⟩
      · rw [(graphRaw R n).degSub_eq_bot h0 h1, Submodule.mem_bot] at hi
        exact ⟨fun _ ↦ by change (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i i.base).1 = 0; rw [hi]; rfl,
               fun _ ↦ by change (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i i.base).2 = 0; rw [hi]; rfl⟩
  · intro h i
    change TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i ∈
      (graphRaw R n).degSub (p + i.deg)
    rw [row_ent_eq_rawAt]
    by_cases h0 : p + i.deg = 0
    · rw [h0, (h i).2 (by omega)]
      intro w; by_cases hw : w = i.base
      · subst hw; simp [rawAt]
      · simp [rawAt, hw]
    · by_cases h1 : p + i.deg = 1
      · rw [h1, (h i).1 h0]
        change ∀ w, (rawAt R i.base 0 (r1 x i) w).1 = 0
        intro w; by_cases hw : w = i.base
        · subst hw; simp [rawAt]
        · simp [rawAt, hw]
      · rw [(h i).1 h0, (h i).2 h1, (graphRaw R n).degSub_eq_bot h0 h1, Submodule.mem_bot]
        funext w; by_cases hw : w = i.base
        · subst hw; simp [rawAt]; rfl
        · simp [rawAt, hw]; rfl

/-- `R`-linear map building a row from linear coordinate maps. -/
private def mkRowLM {withPin : Bool} {n : ℕ} {V : Type} [AddCommGroup V] [Module R V]
    (f0 : V → ∀ i : SuccIdx, Fin (graphDim0 n i.base) → R)
    (f1 : V → ∀ i : SuccIdx, Fin (graphDim1 n i.base) → R)
    (ha0 : ∀ a b i, f0 (a + b) i = f0 a i + f0 b i)
    (ha1 : ∀ a b i, f1 (a + b) i = f1 a i + f1 b i)
    (hs0 : ∀ (c : R) a i, f0 (c • a) i = c • f0 a i)
    (hs1 : ∀ (c : R) a i, f1 (c • a) i = c • f1 a i) :
    V →ₗ[R] (succRow R withPin n).M where
  toFun v := mkRow R (f0 v) (f1 v)
  map_add' a b := row_ext R
    (fun i ↦ by rw [r0_mkRow, r0_add, r0_mkRow, r0_mkRow, ha0])
    (fun i ↦ by rw [r1_mkRow, r1_add, r1_mkRow, r1_mkRow, ha1])
  map_smul' c a := row_ext R
    (fun i ↦ by rw [r0_mkRow, RingHom.id_apply, r0_smul, r0_mkRow, hs0])
    (fun i ↦ by rw [r1_mkRow, RingHom.id_apply, r1_smul, r1_mkRow, hs1])

/-- Helper: action of `eP1 R v` on `succRow R withPin n`. -/
private lemma succRow_r0_idem {withPin : Bool} {n : ℕ} (v : Fin 8)
    (x : (succRow R withPin n).M) (i : SuccIdx) :
    r0 ((succRow R withPin n).rmodule.smul (op (eP1 (withPin := withPin) R v)) x) i =
      if i.vert = v then r0 x i else 0 := by
  change ((∑ j : SuccIdx, (graphLocU R withPin n).rmodule.smul
      (op (TwistEnd.val (p1SuccDataU R withPin)
        ((p1SuccBaseHom R withPin (p1SuccNu R withPin)).toAlgebraHom (eP1 R v)) j i))
      (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x j)) i.base).1 = _
  rw [Finset.sum_apply, Prod.fst_sum]
  rw [Finset.sum_eq_single i]
  · rw [p1SuccBaseHom_idem]
    change ((graphLocU R withPin n).rmodule.smul (op ((p1LocUHom R withPin).toAlgebraHom
        (sVal R (sIdem R v) i i))) _ i.base).1 = _
    rw [val_sIdem]
    by_cases hv : i.vert = v
    · rw [if_pos ⟨rfl, hv⟩, if_pos hv]
      have hcut := (show TwistRow.sub (p1SuccDataU R withPin) (graphLocU R withPin n) from x).2 i
      exact congrArg (fun z : (graphRaw R n).Carrier ↦ (z i.base).1) hcut
    · rw [if_neg (fun ⟨_, h⟩ ↦ hv h), if_neg hv, map_zero, MulOpposite.op_zero]
      letI := (graphLocU R withPin n).rmodule
      have hz : (graphLocU R withPin n).rmodule.smul 0
          (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i) = 0 := zero_smul _ _
      rw [hz]; rfl
  · intro j _ hji
    rw [p1SuccBaseHom_idem]
    change ((graphLocU R withPin n).rmodule.smul (op ((p1LocUHom R withPin).toAlgebraHom
        (sVal R (sIdem R v) j i))) _ i.base).1 = 0
    rw [val_sIdem, if_neg (fun ⟨h, _⟩ ↦ hji h), map_zero, MulOpposite.op_zero]
    letI := (graphLocU R withPin n).rmodule
    have hz : (graphLocU R withPin n).rmodule.smul 0
        (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x j) = 0 := zero_smul _ _
    rw [hz]; rfl
  · simp

private lemma succRow_r1_idem {withPin : Bool} {n : ℕ} (v : Fin 8)
    (x : (succRow R withPin n).M) (i : SuccIdx) :
    r1 ((succRow R withPin n).rmodule.smul (op (eP1 (withPin := withPin) R v)) x) i =
      if i.vert = v then r1 x i else 0 := by
  change ((∑ j : SuccIdx, (graphLocU R withPin n).rmodule.smul
      (op (TwistEnd.val (p1SuccDataU R withPin)
        ((p1SuccBaseHom R withPin (p1SuccNu R withPin)).toAlgebraHom (eP1 R v)) j i))
      (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x j)) i.base).2 = _
  rw [Finset.sum_apply, Prod.snd_sum]
  rw [Finset.sum_eq_single i]
  · rw [p1SuccBaseHom_idem]
    change ((graphLocU R withPin n).rmodule.smul (op ((p1LocUHom R withPin).toAlgebraHom
        (sVal R (sIdem R v) i i))) _ i.base).2 = _
    rw [val_sIdem]
    by_cases hv : i.vert = v
    · rw [if_pos ⟨rfl, hv⟩, if_pos hv]
      have hcut := (show TwistRow.sub (p1SuccDataU R withPin) (graphLocU R withPin n) from x).2 i
      exact congrArg (fun z : (graphRaw R n).Carrier ↦ (z i.base).2) hcut
    · rw [if_neg (fun ⟨_, h⟩ ↦ hv h), if_neg hv, map_zero, MulOpposite.op_zero]
      letI := (graphLocU R withPin n).rmodule
      have hz : (graphLocU R withPin n).rmodule.smul 0
          (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x i) = 0 := zero_smul _ _
      rw [hz]; rfl
  · intro j _ hji
    rw [p1SuccBaseHom_idem]
    change ((graphLocU R withPin n).rmodule.smul (op ((p1LocUHom R withPin).toAlgebraHom
        (sVal R (sIdem R v) j i))) _ i.base).2 = 0
    rw [val_sIdem, if_neg (fun ⟨h, _⟩ ↦ hji h), map_zero, MulOpposite.op_zero]
    letI := (graphLocU R withPin n).rmodule
    have hz : (graphLocU R withPin n).rmodule.smul 0
        (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x j) = 0 := zero_smul _ _
    rw [hz]; rfl
  · simp

/-- Explicit right action of an `SMat` matrix on a row `x : (succRow R withPin n).M`. -/
private def evalMat {withPin : Bool} {n : ℕ} (A : SMat (withPin := withPin) R)
    (x : (succRow R withPin n).M) (i : SuccIdx) : (graphRaw R n).Carrier :=
  ∑ j : SuccIdx, ((graphRaw R n).action withPin (sVal R A j i)).unop
    (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x j)

private lemma evalMat_zero {withPin : Bool} {n : ℕ} (x : (succRow R withPin n).M) (i : SuccIdx) :
    evalMat R (0 : SMat (withPin := withPin) R) x i = 0 := by
  simp [evalMat, show ∀ j, sVal R (0 : SMat (withPin := withPin) R) j i = 0 from fun _ ↦ rfl]

private lemma evalMat_add {withPin : Bool} {n : ℕ} (A B : SMat (withPin := withPin) R)
    (x : (succRow R withPin n).M) (i : SuccIdx) :
    evalMat R (A + B) x i = evalMat R A x i + evalMat R B x i := by
  simp [evalMat, sVal_add, Finset.sum_add_distrib]

private lemma evalMat_neg {withPin : Bool} {n : ℕ} (A : SMat (withPin := withPin) R)
    (x : (succRow R withPin n).M) (i : SuccIdx) :
    evalMat R (-A) x i = -evalMat R A x i := by
  simp [evalMat, sVal_neg, Finset.sum_neg_distrib]

private lemma evalMat_sub {withPin : Bool} {n : ℕ} (A B : SMat (withPin := withPin) R)
    (x : (succRow R withPin n).M) (i : SuccIdx) :
    evalMat R (A - B) x i = evalMat R A x i - evalMat R B x i := by
  rw [sub_eq_add_neg, evalMat_add, evalMat_neg, sub_eq_add_neg]

private lemma evalMat_sum {withPin : Bool} {n : ℕ} {α : Type*} (s : Finset α)
    (g : α → SMat (withPin := withPin) R) (x : (succRow R withPin n).M) (i : SuccIdx) :
    evalMat R (∑ a ∈ s, g a) x i = ∑ a ∈ s, evalMat R (g a) x i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalMat_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, evalMat_add, ih]

private lemma evalMat_single {withPin : Bool} {n : ℕ} (a b : SuccIdx)
    (z : pathAlgebra R (P1V withPin)) (x : (succRow R withPin n).M) (i : SuccIdx) :
    evalMat R (sSingle R a b z) x i =
      if i = b then
        (graphRaw R n).projV b.base (((graphRaw R n).action withPin z).unop
          (TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n) x a))
      else 0 := by
  unfold evalMat
  rw [Finset.sum_eq_single a (fun j _ hja ↦ by
    rw [val_sSingle, if_neg (fun ⟨h, _⟩ ↦ hja h), map_zero]; rfl) (by simp)]
  rw [val_sSingle]
  by_cases hib : i = b
  · subst hib; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl]
    simp only [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, eP1,
      (graphRaw R n).action_vertexIdempotent]
    congr 1; congr 1
    exact (congrArg _ (row_ent_eq_rawAt R x a)).trans
      ((rawAt_projV R a.base _ _).trans (row_ent_eq_rawAt R x a).symm)
  · rw [if_neg (fun ⟨_, h⟩ ↦ hib h), if_neg hib, map_zero]; rfl

private lemma succRow_ent_smul_sToUMat {withPin : Bool} {n : ℕ} {a : (p1Alg R withPin).A}
    {A : SMat (withPin := withPin) R}
    (h : (p1SuccBaseHom R withPin (p1SuccNu R withPin)).toAlgebraHom a = sToUMat R withPin A)
    (x : (succRow R withPin n).M) (i : SuccIdx) :
    TwistRow.ent (p1SuccDataU R withPin) (graphLocU R withPin n)
      ((succRow R withPin n).rmodule.smul (op a) x) i = evalMat R A x i := by
  change ∑ j : SuccIdx, (graphLocU R withPin n).rmodule.smul
    (op (TwistEnd.val (p1SuccDataU R withPin)
      ((p1SuccBaseHom R withPin (p1SuccNu R withPin)).toAlgebraHom a) j i)) _ = _
  rw [h]
  exact Finset.sum_congr rfl fun j _ ↦ graphLocU_smul_incl R withPin n (sVal R A j i) _

/-- Exact differential `succRow_d` on any element `x` (without requiring homogeneity),
evaluated on `r0` and `r1` at every generator `i : SuccIdx`. -/
private def sD0 {n : ℕ} (x : (succRow R false n).M) :
    ∀ i : SuccIdx, Fin (graphDim0 n i.base) → R
  | .p0r =>
    match n with
    | 0 => fun j ↦ polyMulX R 1 (r0 x .p0y) j - polyMulY R 1 (r0 x .p0x) j
    | _ + 1 => 0
  | .r0q => fun j ↦
    (if j.1 = n + 1 then r0 x (.r0a 0) 0
     else if j.1 = n + 2 then r0 x (.r0a 1) 0
     else 0) -
    (if j.1 = 0 then r0 x (.r0b 0) 0
     else if j.1 = 1 then r0 x (.r0b 1) 0
     else 0)
  | .r1q => fun j ↦
    (if j.1 = n + 1 then r0 x (.r1a 0) 0
     else if j.1 = n + 2 then r0 x (.r1a 1) 0
     else if j.1 = n + 3 then r0 x (.r1a 2) 0
     else 0) -
    (if j.1 = 0 then r0 x (.r1b 0) 0
     else if j.1 = 1 then r0 x (.r1b 1) 0
     else if j.1 = 2 then r0 x (.r1b 2) 0
     else 0)
  | .q1x => polyMulY R (n + 3) (r0 x .q1r)
  | .q1y => -polyMulX R (n + 3) (r0 x .q1r)
  | _ => 0

private def sD1 {n : ℕ} (x : (succRow R false n).M) :
    ∀ i : SuccIdx, Fin (graphDim1 n i.base) → R
  | .p0r =>
    match n with
    | 0 | 1 => 0
    | m + 2 => fun j ↦ dualMulY R m (r1 x .p0x) j - dualMulX R m (r1 x .p0y) j
  | _ => 0

private lemma rawAt_labelEnd_deg0 {n : ℕ} (l : P1Label) (hl : l.deg = 0)
    (a0 : Fin (graphDim0 n l.tgt) → R) (a1 : Fin (graphDim1 n l.tgt) → R) :
    (graphRaw R n).labelEnd l (rawAt R l.tgt a0 a1) =
      rawAt R l.src (graphAct00 R n l hl a0) (graphAct11 R n l hl a1) := by
  funext w; by_cases hw : w = l.src
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self, dite_eq_left hl]
    simp [rawAt, graphRaw]
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; simp [rawAt, hw]

private lemma rawAt_labelEnd_degNeg1 {n : ℕ} (l : P1Label) (hl : l.deg = -1)
    (a0 : Fin (graphDim0 n l.tgt) → R) (a1 : Fin (graphDim1 n l.tgt) → R) :
    (graphRaw R n).labelEnd l (rawAt R l.tgt a0 a1) =
      rawAt R l.src (graphAct10 R n l hl a1) 0 := by
  funext w; by_cases hw : w = l.src
  · subst hw; rw [(graphRaw R n).labelEnd_apply_self]
    have h0 : l.deg ≠ 0 := by omega
    rw [dite_eq_right h0, dite_eq_left hl]
    simp [rawAt, graphRaw]
  · rw [(graphRaw R n).labelEnd_apply_ne hw]; simp [rawAt, hw]

private lemma gm_zero {n : ℕ} (v : Fin 8) :
    (0 : (graphMod R false n).M) v = 0 := rfl
private lemma gm_add {n : ℕ} (a b : (graphMod R false n).M) (v : Fin 8) :
    (a + b) v = a v + b v := rfl
private lemma gm_smul {n : ℕ} (c : R) (a : (graphMod R false n).M) (v : Fin 8) :
    (c • a) v = c • a v := rfl

set_option maxHeartbeats 800000 in
private lemma succRow_d_eq {n : ℕ} (x : (succRow R false n).M) :
    (succRow R false n).d x = mkRow R (sD0 R x) (sD1 R x) := by
  induction x using DirectSum.Decomposition.inductionOn (succRow R false n).grading with
  | zero =>
    rw [map_zero]; refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [r0_zero, r0_mkRow]; cases i <;> try rfl
      · rcases n with _ | _
        · funext j; simp [sD0, r0_zero]
        · rfl
      · funext j; simp [sD0, r0_zero]
      · funext j; simp [sD0, r0_zero]
      · funext j; simp [sD0, r0_zero]
      · funext j; simp [sD0, r0_zero]
    · rw [r1_zero, r1_mkRow]; cases i <;> try rfl
      rcases n with _ | _ | m
      · rfl
      · rfl
      · funext j; simp [sD1, r1_zero]
  | add a b ha hb =>
    rw [map_add, ha, hb]
    refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [r0_add, r0_mkRow, r0_mkRow, r0_mkRow]
      cases i with
      | p0r =>
        rcases n with _ | _
        · funext j; simp only [sD0, Pi.add_apply, r0_add, map_add]; ring
        · exact add_zero 0
      | r0q => funext j; simp only [sD0, Pi.add_apply, r0_add]; split_ifs <;> ring
      | r1q => funext j; simp only [sD0, Pi.add_apply, r0_add]; split_ifs <;> ring
      | q1x => funext j; simp only [sD0, Pi.add_apply, r0_add, map_add]
      | q1y => funext j; simp only [sD0, Pi.add_apply, Pi.neg_apply, r0_add, map_add]; ring
      | _ => simp [sD0]
    · rw [r1_add, r1_mkRow, r1_mkRow, r1_mkRow]
      cases i with
      | p0r =>
        rcases n with _ | _ | m
        · exact add_zero 0
        · exact add_zero 0
        · funext j; simp only [sD1, Pi.add_apply, r1_add, map_add]; ring
      | _ => simp [sD1]
  | @homogeneous p x =>
    have hx := (mem_succRow_grading_iff R).mp x.2
    have hd_ent : ∀ i : SuccIdx,
        TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) i =
        -((p.negOnePow : ℤ) • ∑ j : SuccIdx,
          ((graphRaw R n).action false (p1SuccDelta R false j i)).unop
            (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) x.1 j)) := fun i ↦ by
      change (TwistRow.dLin (p1SuccDataU R false) (graphLocU R false n) x.1).1 i = _
      rw [TwistRow.dLin_of_mem (p1SuccDataU R false) (graphLocU R false n) x.2]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun j _ ↦ graphLocU_smul_incl R false n (p1SuccDelta R false j i) _
    have hsum_delta : ∀ (i : SuccIdx) (s : Finset SuccIdx),
        (∀ j, j ∉ s → p1SuccDelta R false j i = 0) →
        ∑ j : SuccIdx, ((graphRaw R n).action false (p1SuccDelta R false j i)).unop
          (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) x.1 j) =
        ∑ j ∈ s, ((graphRaw R n).action false (p1SuccDelta R false j i)).unop
          (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) x.1 j) := fun i s hs ↦
      (Finset.sum_subset (Finset.subset_univ s) fun j _ hj ↦ by
        rw [hs j hj, map_zero]; rfl).symm
    have hzero_i : ∀ i : SuccIdx, (∀ j, p1SuccDelta R false j i = 0) →
        TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) i = 0 :=
      fun i hi ↦ by rw [hd_ent i, hsum_delta i ∅ (fun j _ ↦ hi j)]; simp
    have hzero_r0 : ∀ i : SuccIdx, (∀ j, p1SuccDelta R false j i = 0) →
        r0 ((succRow R false n).d x.1) i = 0 := fun i hi ↦ by
      change (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) i i.base).1 = 0
      rw [hzero_i i hi]; rfl
    have hzero_r1 : ∀ i : SuccIdx, (∀ j, p1SuccDelta R false j i = 0) →
        r1 ((succRow R false n).d x.1) i = 0 := fun i hi ↦ by
      change (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) i i.base).2 = 0
      rw [hzero_i i hi]; rfl
    have hact_r0a : ∀ (k : Fin 2) (j : Fin (n + 3)),
        (((graphRaw R n).action false (at_ R * aq0 R k.succ)).unop
          (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) x.1 (.r0a k)) 6).1 j =
        if j.1 = n + k.succ.1 then -r0 x.1 (.r0a k) 0 else 0 := fun k j ↦ by
      rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, row_ent_eq_rawAt]
      simp only [at_, aq0, (graphRaw R n).action_pA]
      rw [rawAt_labelEnd_deg0 R .t rfl, rawAt_labelEnd_deg0 R (.q 0 k.succ) rfl]
      simp [rawAt, graphAct00, mkLM]
    have hact_r0b : ∀ (k : Fin 2) (j : Fin (n + 3)),
        (((graphRaw R n).action false (at_ R * aq1 R k.castSucc)).unop
          (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) x.1 (.r0b k)) 6).1 j =
        if j.1 = k.castSucc.1 then r0 x.1 (.r0b k) 0 else 0 := fun k j ↦ by
      rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, row_ent_eq_rawAt]
      simp only [at_, aq1, (graphRaw R n).action_pA]
      rw [rawAt_labelEnd_deg0 R .t rfl, rawAt_labelEnd_deg0 R (.q 1 k.castSucc) rfl]
      simp [rawAt, graphAct00, mkLM]
    have hact_r0c : ∀ (k : Fin 3),
        ((graphRaw R n).action false (-(at_ R * aV R k.succ))).unop
          (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) x.1 (.r0c k)) = 0 := fun k ↦ by
      rw [map_neg, MulOpposite.unop_neg, LinearMap.neg_apply, P1ZeroDiffRaw.action_mul,
        LinearMap.comp_apply, aV, (graphRaw R n).action_pA,
        graphRaw_labelEnd_eq_zero' R n (.vz 0 k.succ) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by simp [P1Label.deg] at h)]
      simp
    have hact_r1a : ∀ (k : Fin 3) (j : Fin (n + 4)),
        (((graphRaw R n).action false (at_ R * aq0 R k * yQ R)).unop
          (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) x.1 (.r1a k)) 7).1 j =
        if j.1 = n + k.1 + 1 then -r0 x.1 (.r1a k) 0 else 0 := fun k j ↦ by
      rw [P1ZeroDiffRaw.action_mul, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply,
        LinearMap.comp_apply, row_ent_eq_rawAt]
      simp only [at_, aq0, yQ, (graphRaw R n).action_pA]
      rw [rawAt_labelEnd_deg0 R .t rfl, rawAt_labelEnd_deg0 R (.q 0 k) rfl,
        rawAt_labelEnd_deg0 R (.kron 2 false) rfl]
      simp only [rawAt, ↓reduceDIte, graphAct00, LinearMap.id_apply, mkLM, LinearMap.coe_mk,
        AddHom.coe_mk, polyMulY]
      split_ifs <;> first | rfl | omega
    have hact_r1b : ∀ (k : Fin 3) (j : Fin (n + 4)),
        (((graphRaw R n).action false (at_ R * aq1 R k * xQ R)).unop
          (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) x.1 (.r1b k)) 7).1 j =
        if j.1 = k.1 then r0 x.1 (.r1b k) 0 else 0 := fun k j ↦ by
      rw [P1ZeroDiffRaw.action_mul, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply,
        LinearMap.comp_apply, row_ent_eq_rawAt]
      simp only [at_, aq1, xQ, (graphRaw R n).action_pA]
      rw [rawAt_labelEnd_deg0 R .t rfl, rawAt_labelEnd_deg0 R (.q 1 k) rfl,
        rawAt_labelEnd_deg0 R (.kron 2 true) rfl]
      simp only [rawAt, ↓reduceDIte, graphAct00, LinearMap.id_apply, mkLM, LinearMap.coe_mk,
        AddHom.coe_mk, polyMulX]
      split_ifs <;> first | rfl | omega
    have hact_r1c : ∀ (k : Fin 4),
        ((graphRaw R n).action false (-(at_ R * aV R k * yQ R))).unop
          (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) x.1 (.r1c k)) = 0 := fun k ↦ by
      simp only [map_neg, MulOpposite.unop_neg, LinearMap.neg_apply, P1ZeroDiffRaw.action_mul,
        LinearMap.comp_apply, aV, (graphRaw R n).action_pA]
      rw [graphRaw_labelEnd_eq_zero' R n (.vz 0 k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by simp [P1Label.deg] at h)]
      simp
    refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [r0_mkRow]
      cases i with
      | p0r =>
        by_cases hp0 : p = 0
        · subst hp0
          have hs := hd_ent .p0r
          rw [hsum_delta .p0r {.p0x, .p0y} (fun j hj ↦ by
            cases j with
            | p0x | p0y => exact absurd (by decide) hj
            | _ => rfl)] at hs
          change (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) .p0r 1).1 = _
          rw [hs]; simp only [Int.negOnePow_zero, Units.val_one, one_smul, Pi.neg_apply,
            Prod.fst_neg, Finset.sum_pair (by decide : SuccIdx.p0x ≠ .p0y), Pi.add_apply,
            Prod.fst_add, p1SuccDelta, map_neg, MulOpposite.unop_neg, LinearMap.neg_apply]
          rw [row_ent_eq_rawAt, row_ent_eq_rawAt]
          simp only [xP, yP, (graphRaw R n).action_pA]
          rw [rawAt_labelEnd_deg0 R (.kron 0 false) rfl, rawAt_labelEnd_deg0 R (.kron 0 true) rfl]
          rcases n with _ | _ | m
          · funext j; simp only [rawAt, ↓reduceDIte, graphAct00, sD0, Pi.neg_apply, Pi.add_apply]
            have : -(polyMulY R 1 (r0 x.1 .p0x) j + -polyMulX R 1 (r0 x.1 .p0y) j) =
                polyMulX R 1 (r0 x.1 .p0y) j - polyMulY R 1 (r0 x.1 .p0x) j := by ring
            exact this
          · funext j; simp only [rawAt, ↓reduceDIte, graphAct00, sD0, LinearMap.zero_apply,
              Pi.zero_apply, neg_zero, add_zero]
          · funext j; exact Fin.elim0 j
        · have hx1 := (hx .p0x).1 (by simp [SuccIdx.deg]; exact hp0)
          have hy1 := (hx .p0y).1 (by simp [SuccIdx.deg]; exact hp0)
          have hd0 : ((succRow R false n).d x.1) ∈ (succRow R false n).grading (p + 1) :=
            (succRow R false n).d_mem p x.1 x.2
          have hdz := ((mem_succRow_grading_iff R).mp hd0 .p0r).1 (by simp [SuccIdx.deg]; exact hp0)
          rw [hdz]; rcases n with _ | _
          · funext j; simp [sD0, hx1, hy1]
          · rfl
      | r0q =>
        by_cases hp0 : p = 0
        · subst hp0
          have hs := hd_ent .r0q
          rw [hsum_delta .r0q {.r0a 0, .r0a 1, .r0b 0, .r0b 1, .r0c 0, .r0c 1, .r0c 2}
            (fun j hj ↦ by
              cases j with
              | r0a k => fin_cases k <;> exact absurd (by decide) hj
              | r0b k => fin_cases k <;> exact absurd (by decide) hj
              | r0c k => fin_cases k <;> exact absurd (by decide) hj
              | _ => rfl)] at hs
          funext j
          change (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) .r0q 6).1 j = _
          rw [hs]
          repeat (rw [Finset.sum_insert (by decide)])
          rw [Finset.sum_singleton]
          simp only [Int.negOnePow_zero, Units.val_one, one_smul, Pi.neg_apply, Prod.fst_neg,
            Pi.add_apply, Prod.fst_add,
            p1SuccDelta, hact_r0c, Pi.zero_apply, Prod.fst_zero, add_zero, hact_r0a, hact_r0b,
            Fin.val_succ, Fin.val_castSucc, Fin.val_zero, Fin.val_one, sD0]
          split_ifs <;> first | omega | ring
        · have hd0 : ((succRow R false n).d x.1) ∈ (succRow R false n).grading (p + 1) :=
            (succRow R false n).d_mem p x.1 x.2
          rw [((mem_succRow_grading_iff R).mp hd0 .r0q).1 (by simp [SuccIdx.deg]; exact hp0)]
          have ha0 := (hx (.r0a 0)).1 (by simp [SuccIdx.deg]; exact hp0)
          have ha1 := (hx (.r0a 1)).1 (by simp [SuccIdx.deg]; exact hp0)
          have hb0 := (hx (.r0b 0)).1 (by simp [SuccIdx.deg]; exact hp0)
          have hb1 := (hx (.r0b 1)).1 (by simp [SuccIdx.deg]; exact hp0)
          funext j; simp [sD0, ha0, ha1, hb0, hb1]
      | r1q =>
        by_cases hp0 : p = 0
        · subst hp0
          have hs := hd_ent .r1q
          rw [hsum_delta .r1q {.r1a 0, .r1a 1, .r1a 2, .r1b 0, .r1b 1, .r1b 2, .r1c 0, .r1c 1, .r1c 2, .r1c 3}
            (fun j hj ↦ by
              cases j with
              | r1a k => fin_cases k <;> exact absurd (by decide) hj
              | r1b k => fin_cases k <;> exact absurd (by decide) hj
              | r1c k => fin_cases k <;> exact absurd (by decide) hj
              | _ => rfl)] at hs
          funext j
          change (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) .r1q 7).1 j = _
          rw [hs]
          repeat (rw [Finset.sum_insert (by decide)])
          rw [Finset.sum_singleton]
          simp only [Int.negOnePow_zero, Units.val_one, one_smul, Pi.neg_apply, Prod.fst_neg,
            Pi.add_apply, Prod.fst_add,
            p1SuccDelta, hact_r1c, Pi.zero_apply, Prod.fst_zero, add_zero, hact_r1a, hact_r1b,
            Fin.val_zero, Fin.val_one, Fin.val_two, sD0]
          split_ifs <;> first | omega | ring
        · have hd0 : ((succRow R false n).d x.1) ∈ (succRow R false n).grading (p + 1) :=
            (succRow R false n).d_mem p x.1 x.2
          rw [((mem_succRow_grading_iff R).mp hd0 .r1q).1 (by simp [SuccIdx.deg]; exact hp0)]
          have ha0 := (hx (.r1a 0)).1 (by simp [SuccIdx.deg]; exact hp0)
          have ha1 := (hx (.r1a 1)).1 (by simp [SuccIdx.deg]; exact hp0)
          have ha2 := (hx (.r1a 2)).1 (by simp [SuccIdx.deg]; exact hp0)
          have hb0 := (hx (.r1b 0)).1 (by simp [SuccIdx.deg]; exact hp0)
          have hb1 := (hx (.r1b 1)).1 (by simp [SuccIdx.deg]; exact hp0)
          have hb2 := (hx (.r1b 2)).1 (by simp [SuccIdx.deg]; exact hp0)
          funext j; simp [sD0, ha0, ha1, ha2, hb0, hb1, hb2]
      | q1x =>
        by_cases hpm : p = -1
        · subst hpm
          have hs := hd_ent .q1x
          rw [hsum_delta .q1x {.q1r} (fun j hj ↦ by
            cases j with | q1r => exact absurd (by decide) hj | _ => rfl)] at hs
          change (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) .q1x 7).1 = _
          rw [hs, Finset.sum_singleton, show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_smul,
            one_smul, neg_neg, p1SuccDelta, row_ent_eq_rawAt, yQ, (graphRaw R n).action_pA,
            rawAt_labelEnd_deg0 R (.kron 2 false) rfl]
          simp [rawAt, graphAct00, sD0]
        · have hd0 := ((mem_succRow_grading_iff R).mp ((succRow R false n).d_mem p x.1 x.2) .q1x).1
            (by simp [SuccIdx.deg]; omega)
          have hr := (hx .q1r).1 (by simp [SuccIdx.deg]; omega)
          rw [hd0]; simp [sD0, hr]
      | q1y =>
        by_cases hpm : p = -1
        · subst hpm
          have hs := hd_ent .q1y
          rw [hsum_delta .q1y {.q1r} (fun j hj ↦ by
            cases j with | q1r => exact absurd (by decide) hj | _ => rfl)] at hs
          change (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) .q1y 7).1 = _
          rw [hs, Finset.sum_singleton, show ((-1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_smul,
            one_smul, neg_neg, p1SuccDelta, map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
            row_ent_eq_rawAt, xQ, (graphRaw R n).action_pA,
            rawAt_labelEnd_deg0 R (.kron 2 true) rfl]
          simp [rawAt, graphAct00, sD0]
        · have hd0 := ((mem_succRow_grading_iff R).mp ((succRow R false n).d_mem p x.1 x.2) .q1y).1
            (by simp [SuccIdx.deg]; omega)
          have hr := (hx .q1r).1 (by simp [SuccIdx.deg]; omega)
          rw [hd0]; simp [sD0, hr]
      | _ => exact hzero_r0 _ fun j ↦ by cases j <;> rfl
    · rw [r1_mkRow]
      cases i with
      | p0r =>
        by_cases hp1 : p = 1
        · subst hp1
          have hs := hd_ent .p0r
          rw [hsum_delta .p0r {.p0x, .p0y} (fun j hj ↦ by
            cases j with
            | p0x | p0y => exact absurd (by decide) hj
            | _ => rfl)] at hs
          change (TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) ((succRow R false n).d x.1) .p0r 1).2 = _
          rw [hs, show ((1 : ℤ).negOnePow : ℤ) = -1 by decide, neg_smul, one_smul, neg_neg,
            Finset.sum_pair (by decide : SuccIdx.p0x ≠ .p0y), Pi.add_apply, Prod.snd_add,
            p1SuccDelta, p1SuccDelta, map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
            row_ent_eq_rawAt, row_ent_eq_rawAt]
          simp only [xP, yP, (graphRaw R n).action_pA]
          rw [rawAt_labelEnd_deg0 R (.kron 0 false) rfl, rawAt_labelEnd_deg0 R (.kron 0 true) rfl]
          rcases n with _ | _ | m
          · funext j; exact Fin.elim0 j
          · funext j; exact Fin.elim0 j
          · funext j; simp [rawAt, graphAct11, sD1, sub_eq_add_neg]
        · have hx1 := (hx .p0x).2 (by simp [SuccIdx.deg]; exact hp1)
          have hy1 := (hx .p0y).2 (by simp [SuccIdx.deg]; exact hp1)
          have hdz := ((mem_succRow_grading_iff R).mp ((succRow R false n).d_mem p x.1 x.2) .p0r).2
            (by simp [SuccIdx.deg]; omega)
          rw [hdz]; rcases n with _ | _ | m
          · rfl
          · rfl
          · funext j; simp [sD1, hx1, hy1]
      | r0q | r1q | q1x | q1y => funext j; exact Fin.elim0 j
      | _ => exact hzero_r1 _ fun j ↦ by cases j <;> rfl

/-- Explicit vertex-wise SDR inclusion `sInc : L_{n+1} → succRow R false n`. -/
private def sInc0 (n : ℕ) (x : (graphRaw R (n + 1)).Carrier) :
    ∀ i : SuccIdx, Fin (graphDim0 n i.base) → R
  | .p0r =>
    match n with
    | 1 => -(x 0).2
    | _ => 0
  | .p1 =>
    match n with
    | 0 => (x 1).1
    | _ + 1 => fun j ↦ Fin.elim0 j
  | .r0a k =>
    match n with
    | 0 => if k.1 = 0 then fun _ ↦ (x 2).1 ⟨0, by simp [graphDim0, r1Dim0_2]⟩ else 0
    | _ + 1 => 0
  | .r0b k =>
    match n with
    | 0 => if k.1 = 1 then fun _ ↦ (x 2).1 ⟨0, by simp [graphDim0, r1Dim0_2]⟩ else 0
    | _ + 1 => 0
  | .r0c k => fun _ ↦ (x 2).1 ⟨r1Dim0_2 (n + 1) + k.1, by simp [graphDim0]⟩
  | .r0q =>
    match n with
    | 0 | 1 => 0
    | m + 2 => fun j ↦
      if h : 2 ≤ j.1 ∧ j.1 ≤ m + 2 then (x 2).2 ⟨m + 2 - j.1, by simp [graphDim1]; omega⟩ else 0
  | .r1a k =>
    match n with
    | 0 => if h : k.1 < 2 then fun _ ↦ (x 3).1 ⟨k.1, by simp [graphDim0, r1Dim0_3]; omega⟩ else 0
    | 1 => if k.1 = 0 then fun _ ↦ (x 3).1 ⟨0, by simp [graphDim0, r1Dim0_3]⟩ else 0
    | _ + 2 => 0
  | .r1b k =>
    match n with
    | 0 => if h : 1 ≤ k.1 then fun _ ↦ (x 3).1 ⟨k.1 - 1, by simp [graphDim0, r1Dim0_3]; omega⟩ else 0
    | 1 => if k.1 = 2 then fun _ ↦ (x 3).1 ⟨0, by simp [graphDim0, r1Dim0_3]⟩ else 0
    | _ + 2 => 0
  | .r1c k => fun _ ↦ (x 3).1 ⟨r1Dim0_3 (n + 1) + k.1, by simp [graphDim0]⟩
  | .r1q =>
    match n with
    | 0 | 1 | 2 => 0
    | m + 3 => fun j ↦
      if h : 3 ≤ j.1 ∧ j.1 ≤ m + 3 then (x 3).2 ⟨m + 3 - j.1, by simp [graphDim1]; omega⟩ else 0
  | .e => (x 4).1
  | .h => (x 5).1
  | .q0 => (x 6).1
  | .q1x => fun j ↦ (x 7).1 j.castSucc
  | .q1y => fun j ↦ if j.1 = n + 3 then (x 7).1 ⟨n + 4, by simp [graphDim0]⟩ else 0
  | _ => 0

private def sInc1 (n : ℕ) (x : (graphRaw R (n + 1)).Carrier) :
    ∀ i : SuccIdx, Fin (graphDim1 n i.base) → R
  | .p0x =>
    match n with
    | 0 | 1 => fun j ↦ Fin.elim0 j
    | _ + 2 => fun j ↦ (x 0).2 j.castSucc
  | .p0y =>
    match n with
    | 0 | 1 => fun j ↦ Fin.elim0 j
    | _ + 2 => fun j ↦ (x 0).2 j.succ
  | .p1 =>
    match n with
    | 0 | 1 => fun j ↦ Fin.elim0 j
    | _ + 2 => (x 1).2
  | _ => 0

/-- Explicit vertex-wise SDR projection `sProj : succRow R false n → L_{n+1}`. -/
private def sProjFun (n : ℕ) (x : (succRow R false n).M) : (graphRaw R (n + 1)).Carrier
  | 0 => (fun j ↦ Fin.elim0 j,
    match n with
    | 0 => fun j ↦ Fin.elim0 j
    | 1 => -r0 x .p0r
    | m + 2 => fun k ↦ if h : k.1 < m + 1 then r1 x .p0x ⟨k.1, h⟩ else r1 x .p0y ⟨m, by simp [graphDim1]⟩)
  | 1 =>
    (match n with | 0 => r0 x .p1 | _ + 1 => fun j ↦ Fin.elim0 j,
     match n with | 0 | 1 => fun j ↦ Fin.elim0 j | _ + 2 => r1 x .p1)
  | 2 =>
    (match n with
     | 0 => fun j ↦ if h : j.1 = 0 then r0 x (.r0a 0) 0 else r0 x (.r0c ⟨j.1 - 1, by have := j.2; simp [graphDim0, r1Dim0_2] at this; omega⟩) 0
     | 1 => fun j ↦ r0 x (.r0c ⟨j.1, j.2⟩) 0
     | _ + 2 => fun j ↦ r0 x (.r0c ⟨j.1, j.2⟩) 0,
     match n with
     | 0 | 1 => fun j ↦ Fin.elim0 j
     | m + 2 => fun j ↦ r0 x .r0q ⟨m + 2 - j.1, by simp [graphDim0]; omega⟩)
  | 3 =>
    (match n with
     | 0 => fun j ↦
       if h : j.1 < 2 then r0 x (.r1a ⟨j.1, by omega⟩) 0
       else r0 x (.r1c ⟨j.1 - 2, by have := j.2; simp [graphDim0, r1Dim0_3] at this; omega⟩) 0
     | 1 => fun j ↦
       if h : j.1 = 0 then r0 x (.r1a 0) 0
       else r0 x (.r1c ⟨j.1 - 1, by have := j.2; simp [graphDim0, r1Dim0_3] at this; omega⟩) 0
     | 2 => fun j ↦ r0 x (.r1c ⟨j.1, j.2⟩) 0
     | _ + 3 => fun j ↦ r0 x (.r1c ⟨j.1, j.2⟩) 0,
     match n with
     | 0 | 1 | 2 => fun j ↦ Fin.elim0 j
     | m + 3 => fun j ↦ r0 x .r1q ⟨m + 3 - j.1, by simp [graphDim0]; omega⟩)
  | 4 => (r0 x .e, fun j ↦ Fin.elim0 j)
  | 5 => (r0 x .h, fun j ↦ Fin.elim0 j)
  | 6 => (r0 x .q0, fun j ↦ Fin.elim0 j)
  | 7 => (fun j ↦
    (if h : j.1 < n + 4 then r0 x .q1x ⟨j.1, h⟩ else 0) +
    (if h : 0 < j.1 then r0 x .q1y ⟨j.1 - 1, by have := j.2; simp only [graphDim0] at this ⊢; omega⟩ else 0),
    fun j ↦ Fin.elim0 j)

/-- Explicit vertex-wise SDR homotopy `sHom : succRow R false n → succRow R false n` (deg `-1`). -/
private def sHom0 (n : ℕ) (x : (succRow R false n).M) :
    ∀ i : SuccIdx, Fin (graphDim0 n i.base) → R
  | .p0x => match n with | 0 => fun _ ↦ -r0 x .p0r ⟨1, by decide⟩ | _ + 1 => fun j ↦ Fin.elim0 j
  | .p0y => match n with | 0 => fun _ ↦ r0 x .p0r ⟨0, by decide⟩ | _ + 1 => fun j ↦ Fin.elim0 j
  | .r0a k =>
    match n with
    | 0 => if k.1 = 1 then fun _ ↦ r0 x .r0q ⟨2, by decide⟩ else 0
    | 1 => fun _ ↦ r0 x .r0q ⟨k.1 + 2, by simp [graphDim0]; omega⟩
    | m + 2 => fun _ ↦ r0 x .r0q ⟨m + 3 + k.1, by simp [graphDim0]; omega⟩
  | .r0b k => fun _ ↦ -r0 x .r0q ⟨k.1, by simp [graphDim0]; omega⟩
  | .r1a k =>
    match n with
    | 0 => if k.1 = 2 then fun _ ↦ r0 x .r1q ⟨3, by decide⟩ else 0
    | 1 => if h : 1 ≤ k.1 then fun _ ↦ r0 x .r1q ⟨k.1 + 2, by simp [graphDim0]; omega⟩ else 0
    | 2 => fun _ ↦ r0 x .r1q ⟨k.1 + 3, by simp [graphDim0]; omega⟩
    | m + 3 => fun _ ↦ r0 x .r1q ⟨m + 4 + k.1, by simp [graphDim0]; omega⟩
  | .r1b k => fun _ ↦ -r0 x .r1q ⟨k.1, by simp [graphDim0]; omega⟩
  | .q1r => fun j ↦ -r0 x .q1y j.castSucc
  | _ => 0

private def sHom1 (n : ℕ) (x : (succRow R false n).M) :
    ∀ i : SuccIdx, Fin (graphDim1 n i.base) → R
  | .p0y =>
    match n with
    | 0 | 1 => fun j ↦ Fin.elim0 j
    | m + 2 => fun j ↦ if h : j.1 < m then -r1 x .p0r ⟨j.1, h⟩ else 0
  | _ => 0

private def sInc (n : ℕ) : (graphMod R false (n + 1)).M →ₗ[R] (succRow R false n).M :=
  mkRowLM R (sInc0 R n) (sInc1 R n)
    (fun a b i ↦ by
      funext j
      cases i with
      | p0r =>
        rcases n with _ | _ | _
        · simp [sInc0]
        · simp only [sInc0, Pi.neg_apply, Pi.add_apply, gm_add, Prod.snd_add]; ring
        · simp [sInc0]
      | p1 => rcases n with _ | _ <;> first | exact Fin.elim0 j | rfl
      | r0a k | r0b k => rcases n with _ | _ <;> dsimp only [sInc0, Pi.add_apply] <;> (try split_ifs) <;> simp [gm_add]
      | r0q => rcases n with _ | _ | m <;> dsimp only [sInc0, Pi.add_apply] <;> (try split_ifs) <;> simp [gm_add]
      | r1a k | r1b k => rcases n with _ | _ | _ <;> dsimp only [sInc0, Pi.add_apply] <;> (try split_ifs) <;> simp [gm_add]
      | r1q => rcases n with _ | _ | _ | m <;> dsimp only [sInc0, Pi.add_apply] <;> (try split_ifs) <;> simp [gm_add]
      | q1y => dsimp only [sInc0, Pi.add_apply]; split_ifs <;> simp [gm_add]
      | _ => simp [sInc0, gm_add])
    (fun a b i ↦ by
      funext j
      cases i with
      | p0x | p0y | p1 => rcases n with _ | _ | m <;> first | exact Fin.elim0 j | rfl
      | _ => dsimp only [sInc1, Pi.add_apply, Pi.zero_apply]; simp)
    (fun c a i ↦ by
      funext j
      cases i with
      | p0r => rcases n with _ | _ | _ <;> simp [sInc0, gm_smul]
      | p1 => rcases n with _ | _ <;> first | exact Fin.elim0 j | rfl
      | r0a k | r0b k => rcases n with _ | _ <;> dsimp only [sInc0, Pi.smul_apply] <;> (try split_ifs) <;> simp [gm_smul]
      | r0q => rcases n with _ | _ | m <;> dsimp only [sInc0, Pi.smul_apply] <;> (try split_ifs) <;> simp [gm_smul]
      | r1a k | r1b k => rcases n with _ | _ | _ <;> dsimp only [sInc0, Pi.smul_apply] <;> (try split_ifs) <;> simp [gm_smul]
      | r1q => rcases n with _ | _ | _ | m <;> dsimp only [sInc0, Pi.smul_apply] <;> (try split_ifs) <;> simp [gm_smul]
      | q1y => dsimp only [sInc0, Pi.smul_apply]; split_ifs <;> simp [gm_smul]
      | _ => simp [sInc0, gm_smul])
    (fun c a i ↦ by
      funext j
      cases i with
      | p0x | p0y | p1 => rcases n with _ | _ | m <;> first | exact Fin.elim0 j | rfl
      | _ => dsimp only [sInc1, Pi.smul_apply, Pi.zero_apply]; simp)

private def sProj (n : ℕ) : (succRow R false n).M →ₗ[R] (graphMod R false (n + 1)).M where
  toFun := sProjFun R n
  map_add' a b := funext fun v ↦ by
    rw [gm_add]
    fin_cases v <;> ext j <;> dsimp only [sProjFun, Pi.add_apply, Prod.fst_add, Prod.snd_add] <;>
      try first | exact Fin.elim0 j | rfl
    · rcases n with _ | _ | m
      · exact Fin.elim0 j
      · dsimp only; simp only [Pi.neg_apply, r0_add, Pi.add_apply]; ring
      · dsimp only; split_ifs <;> rfl
    · rcases n with _ | _ <;> first | exact Fin.elim0 j | rfl
    · rcases n with _ | _ | m <;> first | exact Fin.elim0 j | rfl
    · rcases n with _ | _ | m
      · dsimp only; split_ifs <;> rfl
      · rfl
      · rfl
    · rcases n with _ | _ | m <;> first | exact Fin.elim0 j | rfl
    · rcases n with _ | _ | _ | m
      · dsimp only; split_ifs <;> rfl
      · dsimp only; split_ifs <;> rfl
      · rfl
      · rfl
    · rcases n with _ | _ | _ | m <;> first | exact Fin.elim0 j | rfl
    · simp only [r0_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c a := funext fun v ↦ by
    rw [RingHom.id_apply, gm_smul]
    fin_cases v <;> ext j <;> dsimp only [sProjFun, Pi.smul_apply, Prod.smul_fst,
      Prod.smul_snd] <;> try first | exact Fin.elim0 j | rfl
    · rcases n with _ | _ | m
      · exact Fin.elim0 j
      · dsimp only; simp only [Pi.neg_apply, r0_smul, Pi.smul_apply, smul_eq_mul]; ring
      · dsimp only; split_ifs <;> rfl
    · rcases n with _ | _ <;> first | exact Fin.elim0 j | rfl
    · rcases n with _ | _ | m <;> first | exact Fin.elim0 j | rfl
    · rcases n with _ | _ | m
      · dsimp only; split_ifs <;> rfl
      · rfl
      · rfl
    · rcases n with _ | _ | m <;> first | exact Fin.elim0 j | rfl
    · rcases n with _ | _ | _ | m
      · dsimp only; split_ifs <;> rfl
      · dsimp only; split_ifs <;> rfl
      · rfl
      · rfl
    · rcases n with _ | _ | _ | m <;> first | exact Fin.elim0 j | rfl
    · simp only [r0_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring

private def sHom (n : ℕ) : (succRow R false n).M →ₗ[R] (succRow R false n).M :=
  mkRowLM R (sHom0 R n) (sHom1 R n)
    (fun a b i ↦ by
      funext j
      cases i with
      | p0x =>
        rcases n with _ | _
        · simp only [sHom0, r0_add, Pi.add_apply]; ring
        · exact Fin.elim0 j
      | p0y =>
        rcases n with _ | _
        · simp only [sHom0, r0_add, Pi.add_apply]
        · exact Fin.elim0 j
      | r0a k =>
        rcases n with _ | _ | m
        · dsimp only [sHom0, Pi.add_apply]; split_ifs <;> simp [r0_add]
        · rfl
        · rfl
      | r0b k | r1b k => simp only [sHom0, r0_add, Pi.add_apply]; ring
      | r1a k =>
        rcases n with _ | _ | _ | m
        · dsimp only [sHom0, Pi.add_apply]; split_ifs <;> simp [r0_add]
        · dsimp only [sHom0, Pi.add_apply]; split_ifs <;> simp [r0_add]
        · rfl
        · rfl
      | q1r => simp only [sHom0, r0_add, Pi.add_apply]; ring
      | _ => dsimp only [sHom0, Pi.add_apply, Pi.zero_apply]; simp)
    (fun a b i ↦ by
      funext j
      cases i with
      | p0y =>
        rcases n with _ | _ | m
        · exact Fin.elim0 j
        · exact Fin.elim0 j
        · dsimp only [sHom1, Pi.add_apply]; split_ifs <;> (try simp only [r1_add, Pi.add_apply, Pi.zero_apply]) <;> ring
      | _ => dsimp only [sHom1, Pi.add_apply, Pi.zero_apply]; simp)
    (fun c a i ↦ by
      funext j
      cases i with
      | p0x =>
        rcases n with _ | _
        · simp only [sHom0, r0_smul, Pi.smul_apply, smul_eq_mul]; ring
        · exact Fin.elim0 j
      | p0y =>
        rcases n with _ | _
        · simp only [sHom0, r0_smul, Pi.smul_apply]
        · exact Fin.elim0 j
      | r0a k =>
        rcases n with _ | _ | m
        · dsimp only [sHom0, Pi.smul_apply]; split_ifs <;> simp [r0_smul]
        · rfl
        · rfl
      | r0b k | r1b k => simp only [sHom0, r0_smul, Pi.smul_apply, smul_eq_mul]; ring
      | r1a k =>
        rcases n with _ | _ | _ | m
        · dsimp only [sHom0, Pi.smul_apply]; split_ifs <;> simp [r0_smul]
        · dsimp only [sHom0, Pi.smul_apply]; split_ifs <;> simp [r0_smul]
        · rfl
        · rfl
      | q1r => simp only [sHom0, r0_smul, Pi.smul_apply, smul_eq_mul]; ring
      | _ => dsimp only [sHom0, Pi.smul_apply, Pi.zero_apply]; simp)
    (fun c a i ↦ by
      funext j
      cases i with
      | p0y =>
        rcases n with _ | _ | m
        · exact Fin.elim0 j
        · exact Fin.elim0 j
        · dsimp only [sHom1, Pi.smul_apply]; split_ifs <;> (try simp only [r1_smul, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]) <;> ring
      | _ => dsimp only [sHom1, Pi.smul_apply, Pi.zero_apply]; simp)

private lemma r0_sInc {n : ℕ} (x : (graphMod R false (n + 1)).M) (i : SuccIdx) :
    r0 (sInc R n x) i = sInc0 R n x i := r0_mkRow R _ _ i
private lemma r1_sInc {n : ℕ} (x : (graphMod R false (n + 1)).M) (i : SuccIdx) :
    r1 (sInc R n x) i = sInc1 R n x i := r1_mkRow R _ _ i
private lemma r0_sHom {n : ℕ} (y : (succRow R false n).M) (i : SuccIdx) :
    r0 (sHom R n y) i = sHom0 R n y i := r0_mkRow R _ _ i
private lemma r1_sHom {n : ℕ} (y : (succRow R false n).M) (i : SuccIdx) :
    r1 (sHom R n y) i = sHom1 R n y i := r1_mkRow R _ _ i

private lemma sInc_idem (n : ℕ) (v : Fin 8) (x : (graphMod R false (n + 1)).M) :
    sInc R n ((graphMod R false (n + 1)).rmodule.smul (op (eP1 (withPin := false) R v)) x) =
      (succRow R false n).rmodule.smul (op (eP1 (withPin := false) R v)) (sInc R n x) := by
  have hp : ∀ w : Fin 8,
      ((graphMod R false (n + 1)).rmodule.smul (op (eP1 (withPin := false) R v)) x) w =
        if h : w = v then h ▸ x v else 0 := fun w ↦ by
    change ((graphRaw R (n + 1)).action false (eP1 R v)).unop x w = _
    rw [eP1, (graphRaw R (n + 1)).action_vertexIdempotent]; rfl
  refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [succRow_r0_idem, r0_sInc, r0_sInc]
    by_cases hv : i.vert = v
    · subst hv; rw [if_pos rfl]
      cases i <;> rcases n with _ | _ | _ | m <;> simp only [sInc0, SuccIdx.vert, hp, ↓reduceDIte]
    · rw [if_neg hv]
      have hne : ∀ w : Fin 8, i.vert = w → w ≠ v := fun w hw hwv ↦ hv (hw.trans hwv)
      cases i <;> rcases n with _ | _ | _ | m <;>
        simp only [sInc0, hp, hne _ rfl, ↓reduceDIte, Prod.fst_zero, Prod.snd_zero,
          Pi.zero_apply, neg_zero] <;>
        first | rfl | (funext j; exact Fin.elim0 j) | (funext j; simp; try split_ifs <;> rfl)
  · rw [succRow_r1_idem, r1_sInc, r1_sInc]
    by_cases hv : i.vert = v
    · subst hv; rw [if_pos rfl]
      cases i <;> rcases n with _ | _ | m <;> simp only [sInc1, SuccIdx.vert, hp, ↓reduceDIte]
    · rw [if_neg hv]
      have hne : ∀ w : Fin 8, i.vert = w → w ≠ v := fun w hw hwv ↦ hv (hw.trans hwv)
      cases i <;> rcases n with _ | _ | m <;>
        simp only [sInc1, hp, hne _ rfl, ↓reduceDIte, Prod.snd_zero, Pi.zero_apply] <;>
        first | rfl | (funext j; exact Fin.elim0 j)

private lemma sInc_mem (n : ℕ) (m : ℤ) (x : (graphMod R false (n + 1)).M)
    (hx : x ∈ (graphMod R false (n + 1)).grading m) :
    sInc R n x ∈ (succRow R false n).grading m := by
  rw [mem_succRow_grading_iff]; intro i
  rw [r0_sInc, r1_sInc]
  by_cases hm0 : m = 0
  · subst hm0
    have hx2 : ∀ v, (x v).2 = 0 := hx
    constructor
    · intro hd; cases i <;> try (simp [SuccIdx.deg] at hd) <;> try rfl
      · rcases n with _ | _ | _ <;> simp [sInc0, hx2]
      · rcases n with _ | _ | _ <;> funext j <;> simp [sInc0, hx2]
      · rcases n with _ | _ | _ | _ <;> funext j <;> simp [sInc0, hx2]
    · intro _; cases i <;> try rfl
      all_goals rcases n with _ | _ | _ <;> funext j <;> first | exact Fin.elim0 j | simp [sInc1, hx2]
  · by_cases hm1 : m = 1
    · subst hm1
      have hx1 : ∀ v, (x v).1 = 0 := by
        have : x ∈ (graphRaw R (n + 1)).degSub 1 := hx
        simp only [P1ZeroDiffRaw.degSub, one_ne_zero, ↓reduceIte, Submodule.mem_mk,
          AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] at this
        exact this
      constructor
      · intro hd; cases i <;> try (simp [SuccIdx.deg] at hd) <;> try rfl
        · rcases n with _ | _ <;> funext j <;> first | exact Fin.elim0 j | simp [sInc0, hx1]
        · rcases n with _ | _ <;> funext j <;> simp [sInc0, hx1] <;> try split_ifs <;> rfl
        · rcases n with _ | _ <;> funext j <;> simp [sInc0, hx1] <;> try split_ifs <;> rfl
        · funext j; simp [sInc0, hx1]
        · rcases n with _ | _ | _ <;> funext j <;> simp [sInc0, hx1] <;> try split_ifs <;> rfl
        · rcases n with _ | _ | _ <;> funext j <;> simp [sInc0, hx1] <;> try split_ifs <;> rfl
        · funext j; simp [sInc0, hx1]
        · funext j; simp [sInc0, hx1]
        · funext j; simp [sInc0, hx1]
        · funext j; simp [sInc0, hx1]
        · funext j; simp [sInc0, hx1]
        · funext j; simp [sInc0, hx1]
      · intro hd; cases i <;> simp [SuccIdx.deg] at hd <;> rfl
    · have hx0 : x = 0 := by
        have : x ∈ (graphRaw R (n + 1)).degSub m := hx
        rwa [(graphRaw R (n + 1)).degSub_eq_bot hm0 hm1, Submodule.mem_bot] at this
      subst hx0
      exact ⟨fun _ ↦ by rw [← r0_sInc, map_zero, r0_zero],
             fun _ ↦ by rw [← r1_sInc, map_zero, r1_zero]⟩

private lemma sProj_mem (n : ℕ) (m : ℤ) (y : (succRow R false n).M)
    (hy : y ∈ (succRow R false n).grading m) :
    sProj R n y ∈ (graphMod R false (n + 1)).grading m := by
  have hy' := (mem_succRow_grading_iff R).mp hy
  by_cases hm0 : m = 0
  · subst hm0; intro v; fin_cases v <;> funext j <;> dsimp only [sProj, LinearMap.coe_mk,
      AddHom.coe_mk, sProjFun] <;> try exact Fin.elim0 j
    · rcases n with _ | _ | _
      · exact Fin.elim0 j
      · simp [(hy' .p0r).1 (by decide)]
      · dsimp only; split_ifs
        · exact congrFun ((hy' .p0x).2 (by decide)) _
        · exact congrFun ((hy' .p0y).2 (by decide)) _
    · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | exact congrFun ((hy' .p1).2 (by decide)) _
    · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | exact congrFun ((hy' .r0q).1 (by decide)) _
    · rcases n with _ | _ | _ | _ <;> first | exact Fin.elim0 j | exact congrFun ((hy' .r1q).1 (by decide)) _
  · by_cases hm1 : m = 1
    · subst hm1
      change ∀ v, (sProjFun R n y v).1 = 0
      intro v; fin_cases v <;> funext j <;> dsimp only [sProjFun] <;> try exact Fin.elim0 j
      · rcases n with _ | _ <;> first | exact Fin.elim0 j | exact congrFun ((hy' .p1).1 (by decide)) _
      · rcases n with _ | _ | _
        · dsimp only; split_ifs
          · exact congrFun ((hy' (.r0a 0)).1 (by decide)) _
          · exact congrFun ((hy' (.r0c _)).1 (by simp [SuccIdx.deg])) _
        · exact congrFun ((hy' (.r0c _)).1 (by simp [SuccIdx.deg])) _
        · exact congrFun ((hy' (.r0c _)).1 (by simp [SuccIdx.deg])) _
      · rcases n with _ | _ | _ | _
        · dsimp only; split_ifs
          · exact congrFun ((hy' (.r1a _)).1 (by simp [SuccIdx.deg])) _
          · exact congrFun ((hy' (.r1c _)).1 (by simp [SuccIdx.deg])) _
        · dsimp only; split_ifs
          · exact congrFun ((hy' (.r1a 0)).1 (by decide)) _
          · exact congrFun ((hy' (.r1c _)).1 (by simp [SuccIdx.deg])) _
        · exact congrFun ((hy' (.r1c _)).1 (by simp [SuccIdx.deg])) _
        · exact congrFun ((hy' (.r1c _)).1 (by simp [SuccIdx.deg])) _
      · exact congrFun ((hy' .e).1 (by decide)) _
      · exact congrFun ((hy' .h).1 (by decide)) _
      · exact congrFun ((hy' .q0).1 (by decide)) _
      · simp [(hy' .q1x).1 (by decide), (hy' .q1y).1 (by decide)]
    · rw [show (graphMod R false (n + 1)).grading m = (graphRaw R (n + 1)).degSub m from rfl,
        (graphRaw R (n + 1)).degSub_eq_bot hm0 hm1, Submodule.mem_bot]
      have h0 : ∀ i : SuccIdx, i.deg = 0 → r0 y i = 0 := fun i hi ↦ (hy' i).1 (by omega)
      have h1' : ∀ i : SuccIdx, i.deg = 0 → r1 y i = 0 := fun i hi ↦ (hy' i).2 (by omega)
      funext v; rw [gm_zero]; fin_cases v <;> ext j <;> dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun] <;>
        try exact Fin.elim0 j
      · rcases n with _ | _ | _
        · exact Fin.elim0 j
        · simp [show r0 y .p0r = 0 from (hy' .p0r).1 (by simp [SuccIdx.deg]; omega)]
        · dsimp only; split_ifs
          · exact congrFun (h1' .p0x rfl) _
          · exact congrFun (h1' .p0y rfl) _
      · rcases n with _ | _ <;> first | exact Fin.elim0 j | exact congrFun (h0 .p1 rfl) _
      · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | exact congrFun (h1' .p1 rfl) _
      · rcases n with _ | _ | _
        · dsimp only; split_ifs
          · exact congrFun (h0 (.r0a 0) rfl) _
          · exact congrFun (h0 (.r0c _) rfl) _
        · exact congrFun (h0 (.r0c _) rfl) _
        · exact congrFun (h0 (.r0c _) rfl) _
      · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | exact congrFun (show r0 y .r0q = 0 from (hy' .r0q).1 (by simp [SuccIdx.deg]; omega)) _
      · rcases n with _ | _ | _ | _
        · dsimp only; split_ifs
          · exact congrFun (h0 (.r1a _) rfl) _
          · exact congrFun (h0 (.r1c _) rfl) _
        · dsimp only; split_ifs
          · exact congrFun (h0 (.r1a 0) rfl) _
          · exact congrFun (h0 (.r1c _) rfl) _
        · exact congrFun (h0 (.r1c _) rfl) _
        · exact congrFun (h0 (.r1c _) rfl) _
      · rcases n with _ | _ | _ | _ <;> first | exact Fin.elim0 j | exact congrFun (show r0 y .r1q = 0 from (hy' .r1q).1 (by simp [SuccIdx.deg]; omega)) _
      · exact congrFun (h0 .e rfl) _
      · exact congrFun (h0 .h rfl) _
      · exact congrFun (h0 .q0 rfl) _
      · simp [h0 .q1x rfl, h0 .q1y rfl]

private lemma sHom_mem (n : ℕ) (m : ℤ) (y : (succRow R false n).M)
    (hy : y ∈ (succRow R false n).grading m) :
    sHom R n y ∈ (succRow R false n).grading (m - 1) := by
  have hy' := (mem_succRow_grading_iff R).mp hy
  rw [mem_succRow_grading_iff]; intro i
  rw [r0_sHom, r1_sHom]
  constructor
  · intro hd; cases i <;> try rfl
    · rcases n with _ | _ <;> first | (funext j; exact Fin.elim0 j) | (funext _; simp [sHom0, (hy' .p0r).1 (by simp [SuccIdx.deg] at hd ⊢; omega)])
    · rcases n with _ | _ <;> first | (funext j; exact Fin.elim0 j) | (funext _; simp [sHom0, (hy' .p0r).1 (by simp [SuccIdx.deg] at hd ⊢; omega)])
    · rcases n with _ | _ | _ <;> (funext _; dsimp only [sHom0]; (try split_ifs) <;> simp [(hy' .r0q).1 (by simp [SuccIdx.deg] at hd ⊢; omega)])
    · funext _; simp [sHom0, (hy' .r0q).1 (by simp [SuccIdx.deg] at hd ⊢; omega)]
    · rcases n with _ | _ | _ | _ <;> (funext _; dsimp only [sHom0]; (try split_ifs) <;> simp [(hy' .r1q).1 (by simp [SuccIdx.deg] at hd ⊢; omega)])
    · funext _; simp [sHom0, (hy' .r1q).1 (by simp [SuccIdx.deg] at hd ⊢; omega)]
    · funext _; simp [sHom0, (hy' .q1y).1 (by simp [SuccIdx.deg] at hd ⊢; omega)]
  · intro hd; cases i <;> try rfl
    rcases n with _ | _ | _ <;> first | (funext j; exact Fin.elim0 j) | (funext _; simp [sHom1, (hy' .p0r).2 (by simp [SuccIdx.deg] at hd ⊢; omega)])

private lemma sHom_idem (n : ℕ) (v : Fin 8) (y : (succRow R false n).M) :
    (succRow R false n).rmodule.smul (op (eP1 (withPin := false) R v))
      (sHom R n ((succRow R false n).rmodule.smul (op (eP1 (withPin := false) R v)) y)) =
    sHom R n ((succRow R false n).rmodule.smul (op (eP1 (withPin := false) R v)) y) := by
  have hr0 : ∀ i : SuccIdx, i.vert ≠ v →
      r0 ((succRow R false n).rmodule.smul (op (eP1 (withPin := false) R v)) y) i = 0 :=
    fun i hi ↦ (succRow_r0_idem R v y i).trans (if_neg hi)
  have hr1 : ∀ i : SuccIdx, i.vert ≠ v →
      r1 ((succRow R false n).rmodule.smul (op (eP1 (withPin := false) R v)) y) i = 0 :=
    fun i hi ↦ (succRow_r1_idem R v y i).trans (if_neg hi)
  refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [succRow_r0_idem]
    by_cases hv : i.vert = v
    · rw [if_pos hv]
    · rw [if_neg hv]; symm
      rw [r0_sHom]
      cases i with
      | p0x | p0y =>
        rcases n with _ | _ <;> funext j <;> first | exact Fin.elim0 j | simp [sHom0, hr0 .p0r hv]
      | r0a k | r0b k =>
        rcases n with _ | _ | _ <;> funext j <;> dsimp only [sHom0] <;> (try split_ifs) <;> simp [hr0 .r0q hv]
      | r1a k | r1b k =>
        rcases n with _ | _ | _ | _ <;> funext j <;> dsimp only [sHom0] <;> (try split_ifs) <;> simp [hr0 .r1q hv]
      | q1r =>
        funext j; simp [sHom0, hr0 .q1y hv]
      | _ => rfl
  · rw [succRow_r1_idem]
    by_cases hv : i.vert = v
    · rw [if_pos hv]
    · rw [if_neg hv]; symm
      rw [r1_sHom]
      cases i <;> try rfl
      rcases n with _ | _ | m <;> funext j <;> first | exact Fin.elim0 j | (dsimp only [sHom1]; split_ifs <;> simp [hr1 .p0r hv])

private lemma sD_sInc (n : ℕ) (x : (graphMod R false (n + 1)).M) :
    (succRow R false n).d (sInc R n x) = 0 := by
  rw [succRow_d_eq]
  refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [r0_mkRow, r0_zero]
    cases i <;> try rfl
    · rcases n with _ | _ <;> first | (funext j; simp [sD0, sInc, mkRowLM, r0_mkRow, sInc0]) | rfl
    · rcases n with _ | _ | m
      · funext j; fin_cases j <;> simp [sD0, r0_sInc, sInc0]
      · funext j; simp [sD0, r0_sInc, sInc0]
      · funext j; simp [sD0, r0_sInc, sInc0]
    · rcases n with _ | _ | _ | m
      · funext j; fin_cases j <;> simp [sD0, r0_sInc, sInc0]
      · funext j; fin_cases j <;> simp [sD0, r0_sInc, sInc0]
      · funext j; simp [sD0, r0_sInc, sInc0]
      · funext j; simp [sD0, r0_sInc, sInc0]
    · funext j; simp [sD0, sInc, mkRowLM, r0_mkRow, sInc0]
    · funext j; simp [sD0, sInc, mkRowLM, r0_mkRow, sInc0]
  · rw [r1_mkRow, r1_zero]
    cases i <;> try rfl
    rcases n with _ | _ | m <;> try rfl
    funext j; simp [sD1, r1_sInc, sInc1, dualMulX, dualMulY]

private lemma sProj_sInc (n : ℕ) (x : (graphMod R false (n + 1)).M) :
    sProj R n (sInc R n x) = x := by
  funext v; fin_cases v <;> ext j <;> dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun] <;>
    try (first | rfl | exact Fin.elim0 j)
  · rcases n with _ | _ | m
    · exact Fin.elim0 j
    · simp [sInc, mkRowLM, r0_mkRow, sInc0]
    · simp only [sInc, mkRowLM, LinearMap.coe_mk, AddHom.coe_mk, r1_mkRow, sInc1]
      split_ifs with h
      · rfl
      · exact congrArg ((x 0).2) (Fin.ext (by
          dsimp only [Fin.val_succ, Fin.val_mk]
          have := j.2; change j.1 < m + 2 at this; omega))
  · rcases n with _ | _ <;> first | rfl | exact Fin.elim0 j
  · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | rfl
  · rcases n with _ | _ | m
    · fin_cases j <;> simp [sInc, mkRowLM, r0_mkRow, sInc0, r1Dim0_2]
    · fin_cases j <;> simp [sInc, mkRowLM, r0_mkRow, sInc0, r1Dim0_2]
    · simp [sInc, mkRowLM, r0_mkRow, sInc0, r1Dim0_2]
  · rcases n with _ | _ | m
    · exact Fin.elim0 j
    · exact Fin.elim0 j
    · simp only [sInc, mkRowLM, LinearMap.coe_mk, AddHom.coe_mk, r0_mkRow, sInc0]
      have hj : j.1 < m + 1 := j.2
      rw [dif_pos (by omega)]
      exact congrArg ((x 2).2) (Fin.ext (by dsimp only; omega))
  · rcases n with _ | _ | _ | m
    · fin_cases j <;> simp [sInc, mkRowLM, r0_mkRow, sInc0, r1Dim0_3]
    · fin_cases j <;> simp [sInc, mkRowLM, r0_mkRow, sInc0, r1Dim0_3]
    · simp [sInc, mkRowLM, r0_mkRow, sInc0, r1Dim0_3]
    · simp [sInc, mkRowLM, r0_mkRow, sInc0, r1Dim0_3]
  · rcases n with _ | _ | _ | m <;> try exact Fin.elim0 j
    simp only [sInc, mkRowLM, LinearMap.coe_mk, AddHom.coe_mk, r0_mkRow, sInc0]
    have hj : j.1 < m + 1 := j.2
    rw [dif_pos (by omega)]
    exact congrArg ((x 3).2) (Fin.ext (by dsimp only; omega))
  · simp only [sInc, mkRowLM, LinearMap.coe_mk, AddHom.coe_mk, r0_mkRow, sInc0, Fin.val_castSucc]
    have hj : j.1 < n + 5 := j.2
    split_ifs with h1 h2 h3 <;> try first | omega | simp
    exact congrArg ((x 7).1) (Fin.ext (by dsimp only; omega))

private lemma sProj_sD (n : ℕ) (y : (succRow R false n).M) :
    sProj R n ((succRow R false n).d y) = 0 := by
  rw [succRow_d_eq]
  funext v; rw [gm_zero]
  fin_cases v <;> ext j <;>
    simp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun,
      Pi.zero_apply, Prod.fst_zero, Prod.snd_zero] <;> try first | rfl | exact Fin.elim0 j
  · rcases n with _ | _ | _
    · exact Fin.elim0 j
    · simp [r0_mkRow, sD0]
    · dsimp only; split_ifs <;> simp [r1_mkRow, sD1]
  · rcases n with _ | _ <;> first | exact Fin.elim0 j | simp [r0_mkRow, sD0]
  · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | simp [r1_mkRow, sD1]
  · rcases n with _ | _ | _ <;> dsimp only <;> (try split_ifs) <;> simp [r0_mkRow, sD0]
  · rcases n with _ | _ | m <;> try exact Fin.elim0 j
    have hj : j.1 < m + 1 := j.2
    simp only [r0_mkRow, sD0]; split_ifs <;> first | omega | ring
  · rcases n with _ | _ | _ | _ <;> dsimp only <;> (try split_ifs) <;> simp [r0_mkRow, sD0]
  · rcases n with _ | _ | _ | m <;> try exact Fin.elim0 j
    have hj : j.1 < m + 1 := j.2
    simp only [r0_mkRow, sD0]; split_ifs <;> first | omega | ring
  · simp only [r0_mkRow, sD0, Pi.neg_apply, polyMulX, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
    have hj : j.1 < n + 5 := j.2
    split_ifs <;> first | omega | (ring) | (rw [← sub_eq_add_neg]; exact sub_eq_zero.mpr (congrArg (r0 y .q1r) (Fin.ext (by dsimp only; omega))))

private lemma sInc_sProj_add_htpy (n : ℕ) (y : (succRow R false n).M) :
    sInc R n (sProj R n y) + (succRow R false n).d (sHom R n y) +
      sHom R n ((succRow R false n).d y) = y := by
  rw [succRow_d_eq, succRow_d_eq]
  refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [r0_add, r0_sInc, r0_sHom, r0_mkRow, sProj, LinearMap.coe_mk, AddHom.coe_mk]
    cases i with
    | p0x => rcases n with _ | _ <;> first | (funext j; exact Fin.elim0 j) | (funext j; fin_cases j; simp [sInc0, sD0, sHom0, r0_mkRow, polyMulX, polyMulY])
    | p0y => rcases n with _ | _ <;> first | (funext j; exact Fin.elim0 j) | (funext j; fin_cases j; simp [sInc0, sD0, sHom0, r0_mkRow, polyMulX, polyMulY])
    | p0r =>
      rcases n with _ | _ | _
      · funext j; fin_cases j <;> simp [sInc0, sD0, sHom0, r0_mkRow, r0_sHom, polyMulX, polyMulY]
      · funext j; simp [sInc0, sD0, sHom0, sProjFun]
      · funext j; exact Fin.elim0 j
    | p1 => rcases n with _ | _ <;> first | (funext j; exact Fin.elim0 j) | simp [sInc0, sD0, sHom0, sProjFun]
    | r0a k => fin_cases k <;> rcases n with _ | _ | m <;> funext j <;> fin_cases j <;>
        simp [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom, graphDim0, r1Dim0_2, Fin.val_zero, Fin.val_one] <;> rfl
    | r0b k => fin_cases k <;> rcases n with _ | _ | m <;> funext j <;> fin_cases j <;>
        simp [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom, graphDim0, r1Dim0_2, Fin.val_zero, Fin.val_one] <;> rfl
    | r0c k => fin_cases k <;> rcases n with _ | _ | m <;> funext j <;> fin_cases j <;>
        (simp only [sInc0, sD0, sHom0, sProjFun, r1Dim0_2, Pi.add_apply, Pi.zero_apply, add_zero]; rfl)
    | r0q =>
      rcases n with _ | _ | m
      · funext j; fin_cases j <;> simp [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom]
      · funext j; fin_cases j <;> simp [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom]
      · funext j; have hj : j.1 < m + 5 := j.2
        simp only [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom, Pi.add_apply, Pi.zero_apply,
          Fin.val_zero, Fin.val_one]
        split_ifs with h1 h2 h3 h4 h5 <;>
          first | omega | (simp only [add_zero, zero_add, sub_zero, zero_sub, neg_neg]; exact congrArg (r0 y .r0q) (Fin.ext (by dsimp only; omega)))
    | r1a k => fin_cases k <;> rcases n with _ | _ | _ | m <;> funext j <;> fin_cases j <;>
        (simp only [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom, r1Dim0_3, Pi.add_apply,
          Pi.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; (try split_ifs) <;>
          first | contradiction | omega | simp)
    | r1b k => fin_cases k <;> rcases n with _ | _ | _ | m <;> funext j <;> fin_cases j <;>
        (simp only [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom, r1Dim0_3, Pi.add_apply,
          Pi.zero_apply, Fin.val_zero, Fin.val_one, Fin.val_two]; (try split_ifs) <;>
          first | contradiction | omega | simp)
    | r1c k => fin_cases k <;> rcases n with _ | _ | _ | m <;> funext j <;> fin_cases j <;>
        (simp only [sInc0, sD0, sHom0, sProjFun, r1Dim0_3, Pi.add_apply, Pi.zero_apply, add_zero]; rfl)
    | r1q =>
      rcases n with _ | _ | _ | m
      · funext j; fin_cases j <;> simp [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom]
      · funext j; fin_cases j <;> simp [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom]
      · funext j; fin_cases j <;> simp [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom]
      · funext j; have hj : j.1 < m + 7 := j.2
        simp only [sInc0, sD0, sHom0, sProjFun, r0_mkRow, r0_sHom, Pi.add_apply, Pi.zero_apply,
          Fin.val_zero, Fin.val_one, Fin.val_two]
        split_ifs <;>
          first | omega | (simp only [add_zero, zero_add, sub_zero, zero_sub, neg_neg]; exact congrArg (r0 y .r1q) (Fin.ext (by dsimp only; omega)))
    | e | h | q0 => simp [sInc0, sD0, sHom0, sProjFun]
    | q1r => funext j; simp [sInc0, sD0, sHom0, r0_mkRow, polyMulX]
    | q1x =>
      funext j; have hj : j.1 < n + 4 := j.2
      simp only [sInc0, sD0, sHom0, sProjFun, r0_sHom, Pi.add_apply, Pi.zero_apply,
        polyMulY, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_castSucc]
      split_ifs <;>
        first | omega | (simp only [add_zero, zero_add]; exact congrArg (r0 y .q1x) (Fin.ext (by dsimp only; omega))) |
          (rw [show (⟨j.1, by omega⟩ : Fin (graphDim0 n 7)) = j from rfl];
           try (rw [show (⟨j.1 - 1, by omega⟩ : Fin (n + 3)).castSucc = ⟨j.1 - 1, by omega⟩ from rfl]);
           ring)
    | q1y =>
      funext j; have hj : j.1 < n + 4 := j.2
      simp only [sInc0, sD0, sHom0, sProjFun, r0_sHom, Pi.add_apply, Pi.neg_apply,
        Pi.zero_apply, polyMulX, LinearMap.coe_mk, AddHom.coe_mk]
      split_ifs <;>
        first | omega | (simp only [add_zero, zero_add, neg_neg, neg_zero]; exact congrArg (r0 y .q1y) (Fin.ext (by dsimp only; omega))) | (simp only [add_zero, zero_add, neg_neg, neg_zero]; rfl)
  · simp only [r1_add, r1_sInc, r1_sHom, r1_mkRow, sProj, LinearMap.coe_mk, AddHom.coe_mk]
    cases i with
    | p0x =>
      rcases n with _ | _ | m <;> try (funext j; exact Fin.elim0 j)
      funext j; have hj : j.1 < m + 1 := j.2
      simp only [sInc1, sD1, sHom1, sProjFun, Pi.add_apply, Pi.zero_apply, Fin.val_castSucc]
      rw [dif_pos hj, add_zero, add_zero]
    | p0y =>
      rcases n with _ | _ | m <;> try (funext j; exact Fin.elim0 j)
      funext j; have hj : j.1 < m + 1 := j.2
      simp only [sInc1, sD1, sHom1, sProjFun, r1_mkRow, r1_sHom, Pi.add_apply, Pi.zero_apply,
        dualMulX, dualMulY, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_succ, Fin.val_castSucc]
      split_ifs with h1 <;>
        first | omega | (simp only [add_zero, zero_add]; exact congrArg (r1 y .p0y) (Fin.ext (by dsimp only; omega))) |
          (change r1 y .p0x ⟨j.1 + 1, _⟩ + 0 + -(r1 y .p0x ⟨j.1 + 1, _⟩ - r1 y .p0y j) = r1 y .p0y j; ring)
    | p0r => rcases n with _ | _ | m <;> first | (funext j; exact Fin.elim0 j) | (funext j; simp [sInc1, sD1, sHom1, r1_sHom, sProjFun, dualMulX, dualMulY])
    | p1 => rcases n with _ | _ | m <;> first | (funext j; exact Fin.elim0 j) | (funext j; simp [sInc1, sD1, sHom1, sProjFun])
    | _ => funext j; exact Fin.elim0 j

/-- `sD` is injective on degree `-1` of `succRow R false n` (which lives solely at `.q1r`). -/
private lemma succRow_d_inj_neg1 (n : ℕ) {y : (succRow R false n).M}
    (hy : y ∈ (succRow R false n).grading (-1)) (hdy : (succRow R false n).d y = 0) : y = 0 := by
  have h := sInc_sProj_add_htpy R n y
  have hp : sProj R n y = 0 := by
    have hm := sProj_mem R n (-1) y hy
    rwa [show (graphMod R false (n + 1)).grading (-1) = (graphRaw R (n + 1)).degSub (-1) from rfl,
      (graphRaw R (n + 1)).degSub_eq_bot (by decide) (by decide), Submodule.mem_bot] at hm
  have hh : sHom R n y = 0 := by
    have hm := (mem_succRow_grading_iff R).mp (sHom_mem R n (-1) y hy)
    exact row_ext R
      (fun i ↦ (hm i).1 (by cases i <;> simp [SuccIdx.deg]))
      (fun i ↦ (hm i).2 (by cases i <;> simp [SuccIdx.deg]))
  rw [hp, hh, hdy, map_zero, map_zero, map_zero, add_zero, add_zero] at h
  exact h.symm

/-- A degree-0 cocycle `y ∈ (succRow R false n)^0` vanishes iff `sProj y = 0`. -/
private lemma succRow_eq_zero_of_deg0_cocycle (n : ℕ) {y : (succRow R false n).M}
    (hy : y ∈ (succRow R false n).grading 0) (hdy : (succRow R false n).d y = 0)
    (hpy : sProj R n y = 0) (hq1r : r0 y .q1x = 0 ∧ r0 y .q1y = 0) : y = 0 := by
  have h := sInc_sProj_add_htpy R n y
  have hh : sHom R n y = 0 := by
    have hm := (mem_succRow_grading_iff R).mp (sHom_mem R n 0 y hy)
    refine row_ext R (fun i ↦ ?_) (fun i ↦ (hm i).2 (by cases i <;> simp [SuccIdx.deg]))
    cases i with
    | q1r => funext j; simp [r0_sHom, sHom0, hq1r.2, r0_zero]
    | _ => exact (hm _).1 (by simp [SuccIdx.deg])
  rw [hpy, hh, hdy, map_zero, map_zero, map_zero, add_zero, add_zero] at h
  exact h.symm

/-- `succRow R false n` vanishes in every degree `p ≤ -2`. -/
private lemma succRow_eq_zero_of_le_neg2 (n : ℕ) {p : ℤ} (hp : p ≤ -2)
    {y : (succRow R false n).M} (hy : y ∈ (succRow R false n).grading p) : y = 0 := by
  have hy' := (mem_succRow_grading_iff R).mp hy
  exact row_ext R
    (fun i ↦ (hy' i).1 (by cases i <;> simp [SuccIdx.deg] <;> omega))
    (fun i ↦ (hy' i).2 (by cases i <;> simp [SuccIdx.deg] <;> omega))

end SuccSDR

/-! ## Section 5: Explicit diagonal-resolution quasi-isomorphism for `withPin = false` -/

section SuccMapFalse

set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R]

private lemma p1Alg_d_pA (l : P1Label) (hl : l.isPin = false) :
    (p1Alg R false).d (pA (withPin := false) R l hl) = p1LabelBoundary (withPin := false) R l :=
  dP1_pA (withPin := false) R l hl

private lemma succRow_ent_smul_pA {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (A : SMat (withPin := false) R)
    (h : p1SuccLabelImg R false (p1SuccNu R false) l = sToUMat R false A)
    (x : (succRow R false n).M) (i : SuccIdx) :
    TwistRow.ent (p1SuccDataU R false) (graphLocU R false n)
      ((succRow R false n).rmodule.smul (op (pA (withPin := false) R l hl)) x) i =
      evalMat R A x i := by
  refine succRow_ent_smul_sToUMat R ?_ x i
  change (p1SuccBaseHom R false (p1SuccNu R false)).toAlgebraHom
    (@ofArrow R (Fin 8) _ (p1DiagQuiver false) l.src l.tgt (mkA (withPin := false) l hl)) = _
  rw [p1SuccBaseHom_ofArrow]; exact h

private lemma evalMat_r0 {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (A : SMat (withPin := false) R)
    (h : p1SuccLabelImg R false (p1SuccNu R false) l = sToUMat R false A)
    (x : (succRow R false n).M) (i : SuccIdx) :
    r0 ((succRow R false n).rmodule.smul (op (pA (withPin := false) R l hl)) x) i =
      (evalMat R A x i i.base).1 :=
  congrArg (fun z : (graphRaw R n).Carrier ↦ (z i.base).1) (succRow_ent_smul_pA R l hl A h x i)

private lemma evalMat_r1 {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (A : SMat (withPin := false) R)
    (h : p1SuccLabelImg R false (p1SuccNu R false) l = sToUMat R false A)
    (x : (succRow R false n).M) (i : SuccIdx) :
    r1 ((succRow R false n).rmodule.smul (op (pA (withPin := false) R l hl)) x) i =
      (evalMat R A x i i.base).2 :=
  congrArg (fun z : (graphRaw R n).Carrier ↦ (z i.base).2) (succRow_ent_smul_pA R l hl A h x i)

private lemma succRow_smul_zero_of_pA {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (h : p1SuccLabelImg R false (p1SuccNu R false) l = 0)
    (x : (succRow R false n).M) :
    (succRow R false n).rmodule.smul (op (pA (withPin := false) R l hl)) x = 0 := by
  have h0 : p1SuccLabelImg R false (p1SuccNu R false) l = sToUMat R false 0 :=
    h.trans (map_zero _).symm
  refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [evalMat_r0 R l hl 0 h0 x i, evalMat_zero]; rfl
  · rw [evalMat_r1 R l hl 0 h0 x i, evalMat_zero]; rfl

private lemma graphRaw_act_zero_of_label (n : ℕ) (l : P1Label) (hl : l.isPin = false)
    (hz : (graphRaw R n).labelEnd l = 0) :
    ((graphRaw R n).action false (pA (withPin := false) R l hl)).unop = 0 := by
  rw [(graphRaw R n).action_pA false l hl, hz]

private lemma graphRaw_act_zero_degLeNeg2 (n : ℕ) (l : P1Label) (hl : l.isPin = false)
    (hd : l.deg ≠ 0) (hd' : l.deg ≠ -1) :
    ((graphRaw R n).action false (pA (withPin := false) R l hl)).unop = 0 :=
  graphRaw_act_zero_of_label R n l hl
    (graphRaw_labelEnd_eq_zero' R n l (fun h ↦ (hd h).elim) (fun h ↦ (hd' h).elim))

private lemma graphRaw_act_abv2_zero (n : ℕ) (k : Fin 3) :
    ((graphRaw R n).action false (av (withPin := false) R k)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.abv 2 k) rfl
    (graphRaw_labelEnd_eq_zero' R n (.abv 2 k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by simp [P1Label.deg] at h))

private lemma graphRaw_act_mn_zero (n : ℕ) (w : Fin 2) :
    ((graphRaw R n).action false (pA (withPin := false) R (.mn w) rfl)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.mn w) rfl
    (graphRaw_labelEnd_eq_zero' R n (.mn w) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by simp [P1Label.deg] at h))

private lemma graphRaw_act_mnR_zero (n : ℕ) (w : Fin 2) (isX : Bool) :
    ((graphRaw R n).action false (pA (withPin := false) R (.mnR w isX) rfl)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.mnR w isX) rfl
    (graphRaw_labelEnd_eq_zero' R n (.mnR w isX) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))

private lemma graphRaw_act_qR_zero (n : ℕ) (w k : Fin 2) :
    ((graphRaw R n).action false (pA (withPin := false) R (.qR w k) rfl)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.qR w k) rfl
    (graphRaw_labelEnd_eq_zero' R n (.qR w k) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))

private lemma graphRaw_act_vz_zero (n : ℕ) (w : Fin 2) (k : Fin 4) :
    ((graphRaw R n).action false (pA (withPin := false) R (.vz w k) rfl)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.vz w k) rfl
    (graphRaw_labelEnd_eq_zero' R n (.vz w k) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by simp [P1Label.deg] at h))

private lemma graphRaw_act_vzR_zero (n : ℕ) (w : Fin 2) (k : Fin 3) :
    ((graphRaw R n).action false (pA (withPin := false) R (.vzR w k) rfl)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.vzR w k) rfl
    (graphRaw_labelEnd_eq_zero' R n (.vzR w k) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))

private lemma graphRaw_act_cR_zero (n : ℕ) (k : Fin 5) :
    ((graphRaw R n).action false (acR (withPin := false) R k)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.cR k) rfl
    (graphRaw_labelEnd_eq_zero' R n (.cR k) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))

private lemma graphRaw_act_abvR0_ne0 (n : ℕ) (k : Fin 4) (hk : k.1 ≠ 0) :
    ((graphRaw R n).action false (aaR (withPin := false) R k)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.abvR 0 k) rfl
    (graphRaw_labelEnd_eq_zero' R n (.abvR 0 k) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ by
      rcases n with _ | _ | _ | m <;> simp [graphAct10, hk]))

private lemma graphRaw_act_abvR1_ne3 (n : ℕ) (k : Fin 4) (hk : k.1 ≠ 3) :
    ((graphRaw R n).action false (abR (withPin := false) R k)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.abvR 1 k) rfl
    (graphRaw_labelEnd_eq_zero' R n (.abvR 1 k) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ by
      rcases n with _ | _ | _ | m <;> simp [graphAct10, hk]))

private lemma graphRaw_act_iotaRX_zero (n : ℕ) :
    ((graphRaw R n).action false (aiotaRX (withPin := false) R)).unop = 0 :=
  graphRaw_act_zero_of_label R n .iotaRX rfl
    (graphRaw_labelEnd_eq_zero' R n .iotaRX (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))

private lemma graphRaw_act_rel1_zero (n : ℕ) (k : Fin 3) :
    ((graphRaw R n).action false (ar1 (withPin := false) R k)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.rel1 k) rfl
    (graphRaw_labelEnd_eq_zero' R n (.rel1 k) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))

private lemma graphRaw_act_rel4_zero (n : ℕ) (k : Fin 3) :
    ((graphRaw R n).action false (ar4 (withPin := false) R k)).unop = 0 :=
  graphRaw_act_zero_of_label R n (.rel4 k) rfl
    (graphRaw_labelEnd_eq_zero' R n (.rel4 k) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))

private lemma graphRaw_act_r4Ent_zero (n : ℕ) (k : Fin 3) :
    ((graphRaw R n).action false (r4Ent (withPin := false) R k)).unop = 0 := by
  unfold r4Ent
  simp only [map_add, map_sub, MulOpposite.unop_add, MulOpposite.unop_sub,
    P1ZeroDiffRaw.action_mul, graphRaw_act_rel4_zero, aNR, aZ, aZR,
    graphRaw_act_mnR_zero, graphRaw_act_vz_zero, graphRaw_act_vzR_zero,
    LinearMap.zero_comp, LinearMap.comp_zero, add_zero, sub_zero]

/-- Helper: single-entry row in degree 0 coordinate `r0`. -/
private def sPt0 {n : ℕ} (i₀ : SuccIdx) (v : Fin (graphDim0 n i₀.base) → R) :
    (succRow R false n).M :=
  mkRow R (fun i ↦ if h : i = i₀ then h ▸ v else 0) (fun _ ↦ 0)

private lemma r0_sPt0 {n : ℕ} (i₀ : SuccIdx) (v : Fin (graphDim0 n i₀.base) → R) (i : SuccIdx) :
    r0 (sPt0 R i₀ v) i = if h : i = i₀ then h ▸ v else 0 := r0_mkRow R _ _ i

private lemma r1_sPt0 {n : ℕ} (i₀ : SuccIdx) (v : Fin (graphDim0 n i₀.base) → R) (i : SuccIdx) :
    r1 (sPt0 R i₀ v) i = 0 := r1_mkRow R _ _ i

private lemma sPt0_mem {n : ℕ} {p : ℤ} (i₀ : SuccIdx) (v : Fin (graphDim0 n i₀.base) → R)
    (hp : p + i₀.deg = 0) :
    sPt0 R i₀ v ∈ (succRow R false n).grading p := by
  rw [mem_succRow_grading_iff]; intro i
  rw [r0_sPt0, r1_sPt0]
  refine ⟨fun h ↦ ?_, fun _ ↦ rfl⟩
  by_cases hi : i = i₀
  · subst hi; exact (h hp).elim
  · rw [dif_neg hi]

private lemma rawAt_zero {n : ℕ} (v : Fin 8) :
    rawAt (n := n) R v 0 0 = 0 := by
  funext w; by_cases h : w = v
  · subst h; simp [rawAt]
  · simp [rawAt, h]

private lemma sPt0_ent {n : ℕ} (i₀ : SuccIdx) (v : Fin (graphDim0 n i₀.base) → R) (a : SuccIdx) :
    TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) (sPt0 R i₀ v) a =
      if h : a = i₀ then rawAt R a.base (h ▸ v) 0 else 0 := by
  rw [row_ent_eq_rawAt, r0_sPt0, r1_sPt0]
  split_ifs with h
  · rfl
  · exact rawAt_zero R a.base

private lemma evalMat_single_sPt0 {n : ℕ} (a b i₀ : SuccIdx)
    (z : pathAlgebra R (P1V false)) (v : Fin (graphDim0 n i₀.base) → R) (i : SuccIdx) :
    evalMat R (sSingle R a b z) (sPt0 R i₀ v) i =
      if i = b then
        if h : a = i₀ then
          (graphRaw R n).projV b.base (((graphRaw R n).action false z).unop (rawAt R a.base (h ▸ v) 0))
        else 0
      else 0 := by
  rw [evalMat_single, sPt0_ent]
  split_ifs with h1 h2
  · rfl
  · simp
  · rfl

private lemma evalMat_single_sPt0_ne {n : ℕ} {a b i₀ : SuccIdx} (h : a ≠ i₀)
    (z : pathAlgebra R (P1V false)) (v : Fin (graphDim0 n i₀.base) → R) (i : SuccIdx) :
    evalMat R (sSingle R a b z) (sPt0 R i₀ v) i = 0 := by
  rw [evalMat_single_sPt0, dif_neg h, ite_self]

private lemma sPt0_idem_smul {n : ℕ} (a b : SuccIdx) (v : R) (ha : a.base = 4) (hb : b.base = 4)
    (i : SuccIdx) :
    evalMat R (sSingle R a b (eP1 (withPin := false) R a.base)) (sPt0 R a (fun _ ↦ v)) i =
      if h : i = b then rawAt R i.base (h ▸ (fun _ : Fin (graphDim0 n b.base) ↦ v)) 0 else 0 := by
  rw [evalMat_single_sPt0, dif_pos rfl]
  by_cases h : i = b
  · subst h; rw [if_pos rfl, dif_pos rfl, eP1, (graphRaw R n).action_vertexIdempotent]
    dsimp only [P1V.toFin, P1V.of]
    rw [rawAt_projV]
    have hab : a.base = i.base := ha.trans hb.symm
    funext w; by_cases hw : w = i.base
    · subst hw; rw [(graphRaw R n).projV_apply_self]
      rw [rawAt, dif_pos hab.symm, rawAt, dif_pos rfl]
      have hrec : ∀ (w : Fin 8) (he : a.base = w),
          (he.symm ▸ (fun _ : Fin (graphDim0 n a.base) ↦ v, (0 : Fin (graphDim1 n a.base) → R)) :
            (Fin (graphDim0 n w) → R) × (Fin (graphDim1 n w) → R)) = (fun _ ↦ v, 0) := by
        intro w he; cases he; rfl
      exact hrec i.base hab
    · rw [(graphRaw R n).projV_apply_ne hw, rawAt, dif_neg hw]
  · rw [if_neg h, dif_neg h]

/-- Right action shorthand on `succRow R false n`. -/
private abbrev srAct {n : ℕ} (a : (p1Alg R false).A) (y : (succRow R false n).M) :
    (succRow R false n).M :=
  (succRow R false n).rmodule.smul (op a) y

private lemma srAct_zero_right {n : ℕ} (a : (p1Alg R false).A) : srAct (n := n) R a 0 = 0 := by
  letI := (succRow R false n).rmodule; exact smul_zero (op a)

private lemma srAct_add_right {n : ℕ} (a : (p1Alg R false).A) (x y : (succRow R false n).M) :
    srAct R a (x + y) = srAct R a x + srAct R a y := by
  letI := (succRow R false n).rmodule; exact smul_add (op a) x y

private lemma srAct_sub_left {n : ℕ} (a b : (p1Alg R false).A) (y : (succRow R false n).M) :
    srAct R (a - b) y = srAct R a y - srAct R b y := by
  letI := (succRow R false n).rmodule
  change op (a - b) • y = op a • y - op b • y
  rw [MulOpposite.op_sub, sub_smul]

private lemma srAct_add_left {n : ℕ} (a b : (p1Alg R false).A) (y : (succRow R false n).M) :
    srAct R (a + b) y = srAct R a y + srAct R b y := by
  letI := (succRow R false n).rmodule
  change op (a + b) • y = op a • y + op b • y
  rw [MulOpposite.op_add, add_smul]

private lemma srAct_neg_left {n : ℕ} (a : (p1Alg R false).A) (y : (succRow R false n).M) :
    srAct R (-a) y = -srAct R a y := by
  letI := (succRow R false n).rmodule
  change op (-a) • y = -(op a • y)
  rw [MulOpposite.op_neg, neg_smul]

private lemma srAct_sum_right {n : ℕ} {α : Type*} (s : Finset α) (a : (p1Alg R false).A)
    (f : α → (succRow R false n).M) :
    srAct R a (∑ x ∈ s, f x) = ∑ x ∈ s, srAct R a (f x) := by
  letI := (succRow R false n).rmodule; exact Finset.smul_sum

private lemma srAct_smul_right {n : ℕ} (c : R) (a : (p1Alg R false).A) (y : (succRow R false n).M) :
    srAct R a (c • y) = c • srAct R a y := by
  letI : Module (p1Alg R false).Aᵐᵒᵖ (succRow R false n).M := (succRow R false n).rmodule
  haveI : IsScalarTower R (p1Alg R false).Aᵐᵒᵖ (succRow R false n).M :=
    (succRow R false n).isScalarTower
  change op a • (c • y) = c • (op a • y)
  have hc : ∀ z : (succRow R false n).M, c • z = op (algebraMap R (p1Alg R false).A c) • z := fun z ↦ by
    rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, MulOpposite.op_one, smul_assoc, one_smul]
  rw [hc y, hc (op a • y), smul_smul, smul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    Algebra.commutes]

private lemma srAct_mul {n : ℕ} (a b : (p1Alg R false).A) (y : (succRow R false n).M) :
    srAct R (a * b) y = srAct R b (srAct R a y) :=
  (succRow R false n).rmodule.mul_smul (op b) (op a) y

/-- If `y ∈ succRow^p` is a cocycle, `a ∈ A^q`, and `op a • y = 0`, then `op (d a) • y = 0`. -/
private lemma succRow_smul_d_eq_zero {n : ℕ} {p q : ℤ} {a : (p1Alg R false).A}
    {y : (succRow R false n).M} (ha : a ∈ (p1Alg R false).grading q)
    (hy : y ∈ (succRow R false n).grading p) (hdy : (succRow R false n).d y = 0)
    (hay : (succRow R false n).rmodule.smul (op a) y = 0) :
    (succRow R false n).rmodule.smul (op ((p1Alg R false).d a)) y = 0 := by
  letI : Module (p1Alg R false).Aᵐᵒᵖ (succRow R false n).M := (succRow R false n).rmodule
  have hay' : op a • y = 0 := hay
  have hleib := (succRow R false n).leibniz p q y a hy ha
  rw [hay', hdy, map_zero, smul_zero, zero_add] at hleib
  have h := congrArg ((p.negOnePow : ℤ) • ·) hleib.symm
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul, smul_zero] at h
  exact h

/-- `succRow` vanishes at vertex `4` in degree `p` whenever `p ≠ 0`. -/
private lemma succRow_vert4_eq_zero {n : ℕ} {p : ℤ} (hp : p ≠ 0)
    {y : (succRow R false n).M} (hy : y ∈ (succRow R false n).grading p)
    (hv : (succRow R false n).rmodule.smul (op (eP1 (withPin := false) R 4)) y = y) :
    y = 0 := by
  have hy' := (mem_succRow_grading_iff R).mp hy
  refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [← hv, succRow_r0_idem]
    cases i with
    | e =>
      rw [if_pos rfl]
      exact (hy' .e).1 (by simp [SuccIdx.deg]; exact hp)
    | _ => simp only [SuccIdx.vert]; rfl
  · rw [← hv, succRow_r1_idem]
    cases i with
    | e => funext j; exact Fin.elim0 j
    | _ => simp only [SuccIdx.vert]; rfl

private lemma succRow_smul_pA_mem {n : ℕ} {p : ℤ} (l : P1Label) (hl : l.isPin = false)
    {y : (succRow R false n).M} (hy : y ∈ (succRow R false n).grading p) :
    (succRow R false n).rmodule.smul (op (pA (withPin := false) R l hl)) y ∈
      (succRow R false n).grading (p + l.deg) :=
  (succRow R false n).smul_mem p l.deg y (pA (withPin := false) R l hl) hy
    (HasSpec.ofLabel (withPin := false) R l hl).deg

private lemma succRow_smul_pA_cut {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (y : (succRow R false n).M) :
    (succRow R false n).rmodule.smul (op (eP1 (withPin := false) R l.src))
      ((succRow R false n).rmodule.smul (op (pA (withPin := false) R l hl)) y) =
    (succRow R false n).rmodule.smul (op (pA (withPin := false) R l hl)) y := by
  have h := (succRow R false n).rmodule.mul_smul
    (op (eP1 (withPin := false) R l.src)) (op (pA (withPin := false) R l hl)) y
  rw [← MulOpposite.op_mul, eP1, (HasSpec.ofLabel (withPin := false) R l hl).right] at h
  exact h.symm

private lemma succRow_smul_pA_cutIn {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (y : (succRow R false n).M) :
    (succRow R false n).rmodule.smul (op (pA (withPin := false) R l hl))
      ((succRow R false n).rmodule.smul (op (eP1 (withPin := false) R l.tgt)) y) =
    (succRow R false n).rmodule.smul (op (pA (withPin := false) R l hl)) y := by
  have h := (succRow R false n).rmodule.mul_smul
    (op (pA (withPin := false) R l hl)) (op (eP1 (withPin := false) R l.tgt)) y
  rw [← MulOpposite.op_mul, eP1, (HasSpec.ofLabel (withPin := false) R l hl).left] at h
  exact h.symm

private lemma succRow_smul_mul {n : ℕ} (a b : (p1Alg R false).A) (y : (succRow R false n).M) :
    (succRow R false n).rmodule.smul (op (a * b)) y =
      (succRow R false n).rmodule.smul (op b) ((succRow R false n).rmodule.smul (op a) y) := by
  letI := (succRow R false n).rmodule
  exact (smul_smul (op b) (op a) y).symm

private lemma row_eq_sPt0 {n : ℕ} {i₀ : SuccIdx} (v : Fin (graphDim0 n i₀.base) → R)
    {z : (succRow R false n).M}
    (hz : ∀ i, TwistRow.ent (p1SuccDataU R false) (graphLocU R false n) z i =
      if h : i = i₀ then rawAt R i.base (h ▸ v) 0 else 0) : z = sPt0 R i₀ v := by
  apply Subtype.ext; funext i; exact (hz i).trans (sPt0_ent R i₀ v i).symm

private lemma sPt0_r0a_xR {n : ℕ} (j : Fin 2) (c : R) :
    srAct R (xR (withPin := false) R) (sPt0 (n := n) R (.r0a j) (fun _ ↦ c)) =
      sPt0 (n := n) R (.r1a j.castSucc) (fun _ ↦ c) := by
  refine row_eq_sPt0 R _ fun i ↦ ?_
  rw [succRow_ent_smul_pA R (.kron 1 true) rfl (succXR R) rfl]
  unfold succXR; simp only [evalMat_add, evalMat_sum]
  rw [Finset.sum_eq_single j (fun b _ hbj ↦ evalMat_single_sPt0_ne R (fun h ↦ hbj (SuccIdx.r0a.inj h)) _ _ i) (by simp),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    evalMat_single_sPt0_ne R (a := .r0q) (by intro h; cases h),
    Finset.sum_eq_single j (fun b _ hbj ↦ evalMat_single_sPt0_ne R (fun h ↦ hbj (SuccIdx.r0a.inj h)) _ _ i) (by simp),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i)]
  have hqr : evalMat R (sSingle R (.r0a j) .r1q (at_ R * aq0R R j))
      (sPt0 (n := n) R (.r0a j) (fun _ ↦ c)) i = 0 := by
    rw [evalMat_single_sPt0, dif_pos rfl, P1ZeroDiffRaw.action_mul, aq0R,
      graphRaw_act_qR_zero, LinearMap.zero_comp]; simp
  rw [hqr]; simp only [zero_add, add_zero]
  exact sPt0_idem_smul R (.r0a j) (.r1a j.castSucc) c rfl rfl i

private lemma sPt0_r0a_yR {n : ℕ} (j : Fin 2) (c : R) :
    srAct R (yR (withPin := false) R) (sPt0 (n := n) R (.r0a j) (fun _ ↦ c)) =
      sPt0 (n := n) R (.r1a j.succ) (fun _ ↦ c) := by
  refine row_eq_sPt0 R _ fun i ↦ ?_
  rw [succRow_ent_smul_pA R (.kron 1 false) rfl (succYR R) rfl]
  unfold succYR; simp only [evalMat_add, evalMat_sum]
  rw [Finset.sum_eq_single j (fun b _ hbj ↦ evalMat_single_sPt0_ne R (fun h ↦ hbj (SuccIdx.r0a.inj h)) _ _ i) (by simp),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    evalMat_single_sPt0_ne R (a := .r0q) (by intro h; cases h),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i)]
  simp only [zero_add, add_zero]
  exact sPt0_idem_smul R (.r0a j) (.r1a j.succ) c rfl rfl i

private lemma sPt0_r0b_xR {n : ℕ} (j : Fin 2) (c : R) :
    srAct R (xR (withPin := false) R) (sPt0 (n := n) R (.r0b j) (fun _ ↦ c)) =
      sPt0 (n := n) R (.r1b j.castSucc) (fun _ ↦ c) := by
  refine row_eq_sPt0 R _ fun i ↦ ?_
  rw [succRow_ent_smul_pA R (.kron 1 true) rfl (succXR R) rfl]
  unfold succXR; simp only [evalMat_add, evalMat_sum]
  rw [Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_single j (fun b _ hbj ↦ evalMat_single_sPt0_ne R (fun h ↦ hbj (SuccIdx.r0b.inj h)) _ _ i) (by simp),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    evalMat_single_sPt0_ne R (a := .r0q) (by intro h; cases h),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i)]
  simp only [zero_add, add_zero]
  exact sPt0_idem_smul R (.r0b j) (.r1b j.castSucc) c rfl rfl i

private lemma sPt0_r0b_yR {n : ℕ} (j : Fin 2) (c : R) :
    srAct R (yR (withPin := false) R) (sPt0 (n := n) R (.r0b j) (fun _ ↦ c)) =
      sPt0 (n := n) R (.r1b j.succ) (fun _ ↦ c) := by
  refine row_eq_sPt0 R _ fun i ↦ ?_
  rw [succRow_ent_smul_pA R (.kron 1 false) rfl (succYR R) rfl]
  unfold succYR; simp only [evalMat_add, evalMat_sum]
  rw [Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_single j (fun b _ hbj ↦ evalMat_single_sPt0_ne R (fun h ↦ hbj (SuccIdx.r0b.inj h)) _ _ i) (by simp),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    evalMat_single_sPt0_ne R (a := .r0q) (by intro h; cases h),
    Finset.sum_eq_single j (fun b _ hbj ↦ evalMat_single_sPt0_ne R (fun h ↦ hbj (SuccIdx.r0b.inj h)) _ _ i) (by simp)]
  have hqr : evalMat R (sSingle R (.r0b j) .r1q (-(at_ R * aq1R R j)))
      (sPt0 (n := n) R (.r0b j) (fun _ ↦ c)) i = 0 := by
    rw [evalMat_single_sPt0, dif_pos rfl, map_neg, MulOpposite.unop_neg, P1ZeroDiffRaw.action_mul,
      aq1R, graphRaw_act_qR_zero, LinearMap.zero_comp]; simp
  rw [hqr]; simp only [zero_add, add_zero]
  exact sPt0_idem_smul R (.r0b j) (.r1b j.succ) c rfl rfl i

private lemma sPt0_r0c_xR {n : ℕ} (j : Fin 3) (c : R) :
    srAct R (xR (withPin := false) R) (sPt0 (n := n) R (.r0c j) (fun _ ↦ c)) =
      sPt0 (n := n) R (.r1c j.castSucc) (fun _ ↦ c) := by
  refine row_eq_sPt0 R _ fun i ↦ ?_
  rw [succRow_ent_smul_pA R (.kron 1 true) rfl (succXR R) rfl]
  unfold succXR; simp only [evalMat_add, evalMat_sum]
  rw [Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_single j (fun b _ hbj ↦ evalMat_single_sPt0_ne R (fun h ↦ hbj (SuccIdx.r0c.inj h)) _ _ i) (by simp),
    evalMat_single_sPt0_ne R (a := .r0q) (by intro h; cases h),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_single j (fun b _ hbj ↦ evalMat_single_sPt0_ne R (fun h ↦ hbj (SuccIdx.r0c.inj h)) _ _ i) (by simp)]
  have hvr : evalMat R (sSingle R (.r0c j) .r1q (-(at_ R * aVR R j)))
      (sPt0 (n := n) R (.r0c j) (fun _ ↦ c)) i = 0 := by
    rw [evalMat_single_sPt0, dif_pos rfl, map_neg, MulOpposite.unop_neg, P1ZeroDiffRaw.action_mul,
      aVR, graphRaw_act_vzR_zero, LinearMap.zero_comp]; simp
  rw [hvr]; simp only [zero_add, add_zero]
  exact sPt0_idem_smul R (.r0c j) (.r1c j.castSucc) c rfl rfl i

private lemma sPt0_r0c_yR {n : ℕ} (j : Fin 3) (c : R) :
    srAct R (yR (withPin := false) R) (sPt0 (n := n) R (.r0c j) (fun _ ↦ c)) =
      sPt0 (n := n) R (.r1c j.succ) (fun _ ↦ c) := by
  refine row_eq_sPt0 R _ fun i ↦ ?_
  rw [succRow_ent_smul_pA R (.kron 1 false) rfl (succYR R) rfl]
  unfold succYR; simp only [evalMat_add, evalMat_sum]
  rw [Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i),
    Finset.sum_eq_single j (fun b _ hbj ↦ evalMat_single_sPt0_ne R (fun h ↦ hbj (SuccIdx.r0c.inj h)) _ _ i) (by simp),
    evalMat_single_sPt0_ne R (a := .r0q) (by intro h; cases h),
    Finset.sum_eq_zero (fun b _ ↦ evalMat_single_sPt0_ne R (by intro h; cases h) _ _ i)]
  simp only [zero_add, add_zero]
  exact sPt0_idem_smul R (.r0c j) (.r1c j.succ) c rfl rfl i

private lemma succRow_av_pair {n : ℕ} (w u0 u1 : (succRow R false n).M)
    (hw : w ∈ (succRow R false n).grading 0) (hdw : (succRow R false n).d w = 0)
    (hx : srAct R (xR (withPin := false) R) w = u0)
    (hy : srAct R (yR (withPin := false) R) w = u1) :
    srAct R (av (withPin := false) R 0) u1 = 0 ∧
    srAct R (av (withPin := false) R 0) u0 = srAct R (av (withPin := false) R 1) u1 ∧
    srAct R (av (withPin := false) R 1) u0 = srAct R (av (withPin := false) R 2) u1 ∧
    srAct R (av (withPin := false) R 2) u0 = 0 := by
  have hnuR : ∀ j : Fin 4, srAct R ((p1Alg R false).d (avR (withPin := false) R j)) w = 0 := fun j ↦
    succRow_smul_d_eq_zero R (HasSpec.ofLabel (withPin := false) R (.abvR 2 j) rfl).deg hw hdw
      (succRow_vert4_eq_zero R (p := -1) (by decide)
        (by simpa [P1Label.deg] using succRow_smul_pA_mem R (.abvR 2 j) rfl hw)
        (succRow_smul_pA_cut R (.abvR 2 j) rfl w))
  have h0 := hnuR 0; have h1 := hnuR 1; have h2 := hnuR 2; have h3 := hnuR 3
  rw [avR, p1Alg_d_pA] at h0 h1 h2 h3
  dsimp only [p1LabelBoundary] at h0 h1 h2 h3
  rw [srAct_sub_left, srAct_mul, srAct_mul, hx, hy, sub_eq_zero] at h1 h2
  rw [srAct_mul, hy] at h0
  rw [srAct_mul, hx] at h3
  exact ⟨h0, h1, h2, h3⟩

private lemma succRow_av_r1c {n : ℕ} (j : Fin 4) (c : R) (l : Fin 3) :
    srAct R (av (withPin := false) R l) (sPt0 (n := n) R (.r1c j) (fun _ ↦ c)) = 0 := by
  have hd : ∀ (b : Fin 3), (succRow R false n).d (sPt0 (n := n) R (.r0c b) (fun _ ↦ c)) = 0 := fun b ↦ by
    rw [succRow_d_eq]; refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [r0_mkRow, r0_zero]; cases i <;> try rfl
      · rcases n with _ | _ <;> first | (funext _; simp [sD0, r0_sPt0]) | rfl
      · funext _; simp [sD0, r0_sPt0]
      · funext _; simp [sD0, r0_sPt0]
      · funext _; simp [sD0, r0_sPt0]
      · funext _; simp [sD0, r0_sPt0]
    · rw [r1_mkRow, r1_zero]; cases i <;> try rfl
      rcases n with _ | _ | _ <;> first | rfl | (funext _; simp [sD1, r1_sPt0])
  obtain ⟨p0_01, p0_00_11, p0_10_21, p0_20⟩ :=
    succRow_av_pair R _ _ _ (sPt0_mem R (.r0c 0) _ rfl) (hd 0) (sPt0_r0c_xR R 0 c) (sPt0_r0c_yR R 0 c)
  obtain ⟨p1_02, p1_01_12, p1_11_22, p1_21⟩ :=
    succRow_av_pair R _ _ _ (sPt0_mem R (.r0c 1) _ rfl) (hd 1) (sPt0_r0c_xR R 1 c) (sPt0_r0c_yR R 1 c)
  obtain ⟨p2_03, p2_02_13, p2_12_23, p2_22⟩ :=
    succRow_av_pair R _ _ _ (sPt0_mem R (.r0c 2) _ rfl) (hd 2) (sPt0_r0c_xR R 2 c) (sPt0_r0c_yR R 2 c)
  fin_cases j <;> fin_cases l
  · exact p0_00_11.trans (p1_11_22.trans p2_22)
  · exact p0_10_21.trans p1_21
  · exact p0_20
  · exact p0_01
  · exact p1_11_22.trans p2_22
  · exact p1_21
  · exact p1_02
  · exact p1_01_12.symm.trans p0_01
  · exact p2_22
  · exact p2_03
  · exact p2_02_13.symm.trans p1_02
  · exact p2_12_23.symm.trans (p1_01_12.symm.trans p0_01)

private lemma succRow_av_zero_extra (l : Fin 3) :
    srAct R (av (withPin := false) R l) (sPt0 (n := 0) R (.r1a 0) (fun _ ↦ 1) + sPt0 (n := 0) R (.r1b 1) (fun _ ↦ 1)) = 0 ∧
    srAct R (av (withPin := false) R l) (sPt0 (n := 0) R (.r1a 1) (fun _ ↦ 1) + sPt0 (n := 0) R (.r1b 2) (fun _ ↦ 1)) = 0 := by
  let w : (succRow R false 0).M := sPt0 R (.r0a 0) (fun _ ↦ 1) + sPt0 R (.r0b 1) (fun _ ↦ 1)
  let u0 : (succRow R false 0).M := sPt0 R (.r1a 0) (fun _ ↦ 1) + sPt0 R (.r1b 1) (fun _ ↦ 1)
  let u1 : (succRow R false 0).M := sPt0 R (.r1a 1) (fun _ ↦ 1) + sPt0 R (.r1b 2) (fun _ ↦ 1)
  have hw_mem : w ∈ (succRow R false 0).grading 0 :=
    Submodule.add_mem _ (sPt0_mem R (.r0a 0) _ rfl) (sPt0_mem R (.r0b 1) _ rfl)
  have hw_d : (succRow R false 0).d w = 0 := by
    rw [succRow_d_eq]; refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    rw [r0_mkRow, r0_zero]; cases i with
    | p0r => funext _; simp [sD0, w, r0_add, r0_sPt0]
    | r0q => funext j; fin_cases j <;> simp [sD0, w, r0_add, r0_sPt0]
    | r1q | q1x | q1y => funext _; simp [sD0, w, r0_add, r0_sPt0]
    | _ => rfl
  have hw_x : srAct R (xR R) w = u0 :=
    (srAct_add_right R _ _ _).trans (congrArg₂ (· + ·) (sPt0_r0a_xR R 0 1) (sPt0_r0b_xR R 1 1))
  have hw_y : srAct R (yR R) w = u1 :=
    (srAct_add_right R _ _ _).trans (congrArg₂ (· + ·) (sPt0_r0a_yR R 0 1) (sPt0_r0b_yR R 1 1))
  obtain ⟨q01, q00_11, q10_21, q20⟩ := succRow_av_pair R w u0 u1 hw_mem hw_d hw_x hw_y
  have hp1_d : (succRow R false 0).d (sPt0 (n := 0) R .p1 (fun _ ↦ 1)) = 0 := by
    rw [succRow_d_eq]; refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    rw [r0_mkRow, r0_zero]; cases i <;> first | rfl | (funext _; simp [sD0, r0_sPt0])
  have hp1_h1 : srAct R (ah1 R) (sPt0 (n := 0) R .p1 (fun _ ↦ 1)) = w := by
    have hpa0 : (((graphRaw R 0).action false (xP R * pa0 R)).unop (rawAt R 0 (fun _ ↦ 1) 0) 4).1 = fun _ ↦ 1 := by
      unfold pa0; simp only [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, xP, ah1, xR, aa, (graphRaw R 0).action_pA false]
      rw [rawAt_labelEnd_deg0 R (.kron 0 true) rfl, rawAt_labelEnd_deg0 R .h1 rfl,
        rawAt_labelEnd_deg0 R (.kron 1 true) rfl, rawAt_labelEnd_deg0 R (.abv 0 0) rfl]
      funext j; fin_cases j; simp [rawAt, graphAct00, polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]; try rfl
    have hpa1 : (((graphRaw R 0).action false (xP R * pa1 R)).unop (rawAt R 0 (fun _ ↦ 1) 0) 4).1 = 0 := by
      unfold pa1; simp only [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, xP, ah1, xR, aa, (graphRaw R 0).action_pA false]
      rw [rawAt_labelEnd_deg0 R (.kron 0 true) rfl, rawAt_labelEnd_deg0 R .h1 rfl,
        rawAt_labelEnd_deg0 R (.kron 1 true) rfl, rawAt_labelEnd_deg0 R (.abv 0 1) rfl]
      funext j; fin_cases j; simp [rawAt, graphAct00, polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]; try rfl
    have hpb0 : (((graphRaw R 0).action false (yP R * pb0 R)).unop (rawAt R 0 (fun _ ↦ 1) 0) 4).1 = 0 := by
      unfold pb0; simp only [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, yP, ah1, xR, ab, (graphRaw R 0).action_pA false]
      rw [rawAt_labelEnd_deg0 R (.kron 0 false) rfl, rawAt_labelEnd_deg0 R .h1 rfl,
        rawAt_labelEnd_deg0 R (.kron 1 true) rfl, rawAt_labelEnd_deg0 R (.abv 1 0) rfl]
      funext j; fin_cases j; simp [rawAt, graphAct00, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]; try rfl
    have hpb1 : (((graphRaw R 0).action false (yP R * pb1 R)).unop (rawAt R 0 (fun _ ↦ 1) 0) 4).1 = fun _ ↦ 1 := by
      unfold pb1; simp only [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, yP, ah1, xR, ab, (graphRaw R 0).action_pA false]
      rw [rawAt_labelEnd_deg0 R (.kron 0 false) rfl, rawAt_labelEnd_deg0 R .h1 rfl,
        rawAt_labelEnd_deg0 R (.kron 1 true) rfl, rawAt_labelEnd_deg0 R (.abv 1 1) rfl]
      funext j; fin_cases j; simp [rawAt, graphAct00, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]; try rfl
    have hq : r0 (srAct R (ah1 R) (sPt0 (n := 0) R .p1 (fun _ ↦ 1))) .r0q = 0 :=
      ((mem_succRow_grading_iff R).mp (succRow_smul_pA_mem R (p := 0) .h1 rfl (sPt0_mem R (p := 0) .p1 _ rfl)) .r0q).1 (by decide)
    refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    by_cases hiq : i = .r0q
    · subst hiq; rw [hq]; simp [w, r0_add, r0_sPt0]
    · rw [evalMat_r0 R .h1 rfl (succH1 R) rfl]
      unfold succH1; simp only [evalMat_add, evalMat_single_sPt0, dif_pos rfl, if_neg hiq]
      cases i with
      | r0a j => fin_cases j <;> (dsimp only; simp only [w, r0_add, r0_sPt0, Pi.add_apply, Prod.fst_add,
          reduceCtorEq, ↓reduceIte, ↓reduceDIte, Prod.fst_zero, Pi.zero_apply, add_zero, zero_add,
          P1ZeroDiffRaw.projV_apply_self, hpa0, hpa1, SuccIdx.r0a.injEq, Fin.reduceEq,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]; try rfl)
      | r0b j => fin_cases j <;> (dsimp only; simp only [w, r0_add, r0_sPt0, Pi.add_apply, Prod.fst_add,
          reduceCtorEq, ↓reduceIte, ↓reduceDIte, Prod.fst_zero, Pi.zero_apply, add_zero, zero_add,
          P1ZeroDiffRaw.projV_apply_self, hpb0, hpb1, SuccIdx.r0b.injEq, Fin.reduceEq,
          Fin.zero_eta, Fin.mk_one, Fin.isValue]; try rfl)
      | r0q => exact (hiq rfl).elim
      | _ => simp [w, r0_add, r0_sPt0]
  have hp1_M : srAct R (aM R) (sPt0 (n := 0) R .p1 (fun _ ↦ 1)) = 0 := by
    refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    rw [evalMat_r0 R (.mn 0) rfl (succM R) rfl]; unfold succM
    rw [evalMat_single_sPt0, dif_pos rfl, P1ZeroDiffRaw.action_mul, aM, graphRaw_act_mn_zero, LinearMap.zero_comp]; simp; rfl
  have hr3 : ∀ j : Fin 2, srAct R ((p1Alg R false).d (pA R (.rel3 j) rfl)) (sPt0 (n := 0) R .p1 (fun _ ↦ 1)) = 0 := fun j ↦
    succRow_smul_d_eq_zero R (p := 0) (q := -1) (HasSpec.ofLabel (withPin := false) R (.rel3 j) rfl).deg
      (sPt0_mem R (p := 0) .p1 _ rfl) hp1_d
      (succRow_vert4_eq_zero R (p := -1) (by decide)
        (by simpa [P1Label.deg] using succRow_smul_pA_mem R (p := 0) (.rel3 j) rfl (sPt0_mem R (p := 0) .p1 _ rfl))
        (succRow_smul_pA_cut R (.rel3 j) rfl _))
  have q00 : srAct R (av R 0) u0 = 0 := by
    have h := hr3 0; rw [p1Alg_d_pA] at h; dsimp only [p1LabelBoundary] at h
    rw [srAct_sub_left, srAct_mul, srAct_mul, hp1_h1, hw_x, hp1_M, sub_zero] at h; exact h
  have q10 : srAct R (av R 1) u0 = 0 := by
    have h := hr3 1; rw [p1Alg_d_pA] at h; dsimp only [p1LabelBoundary] at h
    rw [srAct_mul, srAct_mul, hp1_h1, hw_x] at h; exact h
  fin_cases l
  · exact ⟨q00, q01⟩
  · exact ⟨q10, q00_11.symm.trans q00⟩
  · exact ⟨q20, q10_21.symm.trans q10⟩

private lemma succRow_av_one_extra (l : Fin 3) :
    srAct R (av (withPin := false) R l)
      (sPt0 (n := 1) R (.r1a 0) (fun _ ↦ 1) + sPt0 (n := 1) R (.r1b 2) (fun _ ↦ 1)) = 0 := by
  let u : (succRow R false 1).M := sPt0 R (.r1a 0) (fun _ ↦ 1) + sPt0 R (.r1b 2) (fun _ ↦ 1)
  have hpr_mem : sPt0 (n := 1) R .p0r (fun _ ↦ -1) ∈ (succRow R false 1).grading 1 :=
    sPt0_mem R .p0r _ (by decide)
  have hpr_d : (succRow R false 1).d (sPt0 (n := 1) R .p0r (fun _ ↦ -1)) = 0 := by
    rw [succRow_d_eq]; refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    rw [r0_mkRow, r0_zero]; cases i <;> first | rfl | (funext _; simp [sD0, r0_sPt0])
  have hpr_h0 : srAct R (ah0 R) (sPt0 (n := 1) R .p0r (fun _ ↦ -1)) = u := by
    have hpa0 : (((graphRaw R 1).action false (-pa0 R)).unop (rawAt R 1 (fun _ ↦ -1) 0) 4).1 = fun _ ↦ 1 := by
      unfold pa0; simp only [map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
        P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, ah1, xR, aa, (graphRaw R 1).action_pA false]
      rw [rawAt_labelEnd_deg0 R .h1 rfl, rawAt_labelEnd_deg0 R (.kron 1 true) rfl, rawAt_labelEnd_deg0 R (.abv 0 0) rfl]
      funext j; fin_cases j; simp [rawAt, graphAct00, mkLM]
    have hpa1 : (((graphRaw R 1).action false (-pa1 R)).unop (rawAt R 1 (fun _ ↦ -1) 0) 4).1 = 0 := by
      unfold pa1; simp only [map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
        P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, ah1, xR, aa, (graphRaw R 1).action_pA false]
      rw [rawAt_labelEnd_deg0 R .h1 rfl, rawAt_labelEnd_deg0 R (.kron 1 true) rfl, rawAt_labelEnd_deg0 R (.abv 0 1) rfl]
      funext j; fin_cases j; simp [rawAt, graphAct00, mkLM]
    have hpb0 : (((graphRaw R 1).action false (-pb0 R)).unop (rawAt R 1 (fun _ ↦ -1) 0) 4).1 = 0 := by
      unfold pb0; simp only [map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
        P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, ah1, xR, ab, (graphRaw R 1).action_pA false]
      rw [rawAt_labelEnd_deg0 R .h1 rfl, rawAt_labelEnd_deg0 R (.kron 1 true) rfl, rawAt_labelEnd_deg0 R (.abv 1 0) rfl]
      funext j; fin_cases j; simp [rawAt, graphAct00, mkLM]
    have hpb1 : (((graphRaw R 1).action false (-pb1 R)).unop (rawAt R 1 (fun _ ↦ -1) 0) 4).1 = fun _ ↦ 1 := by
      unfold pb1; simp only [map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
        P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, ah1, xR, ab, (graphRaw R 1).action_pA false]
      rw [rawAt_labelEnd_deg0 R .h1 rfl, rawAt_labelEnd_deg0 R (.kron 1 true) rfl, rawAt_labelEnd_deg0 R (.abv 1 1) rfl]
      funext j; fin_cases j; simp [rawAt, graphAct00, mkLM]
    have hq : r0 (srAct R (ah0 R) (sPt0 (n := 1) R .p0r (fun _ ↦ -1))) .r1q = 0 :=
      ((mem_succRow_grading_iff R).mp (succRow_smul_pA_mem R .h0 rfl hpr_mem) .r1q).1 (by decide)
    refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    by_cases hiq : i = .r1q
    · subst hiq; rw [hq]; simp [u, r0_add, r0_sPt0]
    · rw [evalMat_r0 R .h0 rfl (succH0 R) rfl]
      unfold succH0
      simp only [evalMat_add, evalMat_single_sPt0, Pi.add_apply, Prod.fst_add,
        reduceCtorEq, ↓reduceDIte, ↓reduceIte, if_neg hiq, Prod.fst_zero, Pi.zero_apply, add_zero, zero_add]
      cases i with
      | r1a j => fin_cases j <;> (dsimp only; simp only [u, r0_add, r0_sPt0, Pi.add_apply, Prod.fst_add,
          reduceCtorEq, ↓reduceIte, ↓reduceDIte, Prod.fst_zero, Pi.zero_apply, add_zero, zero_add,
          P1ZeroDiffRaw.projV_apply_self, hpa0, hpa1, SuccIdx.r1a.injEq, Fin.reduceEq,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ite_self]; try simp)
      | r1b j => fin_cases j <;> (dsimp only; simp only [u, r0_add, r0_sPt0, Pi.add_apply, Prod.fst_add,
          reduceCtorEq, ↓reduceIte, ↓reduceDIte, Prod.fst_zero, Pi.zero_apply, add_zero, zero_add,
          P1ZeroDiffRaw.projV_apply_self, hpb0, hpb1, SuccIdx.r1b.injEq, Fin.reduceEq,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ite_self]; try simp)
      | r1q => exact (hiq rfl).elim
      | _ => simp [u, r0_add, r0_sPt0]
  have hpr_xP : srAct R (xP R) (sPt0 (n := 1) R .p0r (fun _ ↦ -1)) = 0 := by
    refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    rw [evalMat_r0 R (.kron 0 true) rfl (succXP R) rfl]; unfold succXP
    rw [evalMat_single_sPt0_ne R (by decide)]; rfl
  have hpr_yP : srAct R (yP R) (sPt0 (n := 1) R .p0r (fun _ ↦ -1)) = 0 := by
    refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    rw [evalMat_r0 R (.kron 0 false) rfl (succYP R) rfl]; unfold succYP
    rw [evalMat_single_sPt0_ne R (by decide)]; rfl
  have hpr_MR : ∀ isX, srAct R (aMR R isX) (sPt0 (n := 1) R .p0r (fun _ ↦ -1)) = 0 := fun isX ↦ by
    refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    rw [evalMat_r0 R (.mnR 0 isX) rfl (succMR R isX) (by cases isX <;> rfl)]
    cases isX with
    | false =>
      unfold succMR; rw [evalMat_add, evalMat_single_sPt0_ne R (a := .p0x) (i₀ := .p0r) (by decide),
        zero_add, evalMat_single_sPt0, dif_pos rfl, map_neg, MulOpposite.unop_neg, aM,
        graphRaw_act_mn_zero]; simp; rfl
    | true =>
      unfold succMR; rw [evalMat_single_sPt0_ne R (a := .p0x) (i₀ := .p0r) (by decide)]; rfl
  have h := succRow_smul_d_eq_zero R (HasSpec.ofLabel (withPin := false) R (.rel3S l) rfl).deg
    hpr_mem hpr_d
    (succRow_vert4_eq_zero R (p := -1) (by decide)
      (by simpa [P1Label.deg] using succRow_smul_pA_mem R (.rel3S l) rfl hpr_mem)
      (succRow_smul_pA_cut R (.rel3S l) rfl _))
  rw [p1Alg_d_pA] at h
  fin_cases l
  · dsimp only [p1LabelBoundary, Fin.isValue] at h
    change srAct R (yP R * ar3 R 0 - (ah0 R * av R 0 + xP R * ah1 R * avR R 0 - aMR R false)) _ = 0 at h
    rw [srAct_sub_left, srAct_sub_left, srAct_add_left, srAct_mul, hpr_yP, srAct_zero_right,
      srAct_mul, hpr_h0, srAct_mul, srAct_mul, hpr_xP, srAct_zero_right, srAct_zero_right, hpr_MR] at h
    simpa using h
  · dsimp only [p1LabelBoundary, Fin.isValue] at h
    change srAct R (xP R * ar3 R 0 - yP R * ar3 R 1 - (-(ah0 R * av R 1) + xP R * ah1 R * avR R 1 - aMR R true)) _ = 0 at h
    rw [srAct_sub_left, srAct_sub_left, srAct_sub_left, srAct_add_left, srAct_neg_left,
      srAct_mul, hpr_xP, srAct_zero_right, srAct_mul, hpr_yP, srAct_zero_right,
      srAct_mul, hpr_h0, srAct_mul, srAct_mul, hpr_xP, srAct_zero_right, srAct_zero_right, hpr_MR] at h
    simpa using h
  · dsimp only [p1LabelBoundary, Fin.isValue] at h
    change srAct R (xP R * ar3 R 1 - (-(ah0 R * av R 2) + xP R * ah1 R * avR R 2 + yP R * ah1 R * avR R 3)) _ = 0 at h
    rw [srAct_sub_left, srAct_add_left, srAct_add_left, srAct_neg_left,
      srAct_mul, hpr_xP, srAct_zero_right, srAct_mul, hpr_h0,
      srAct_mul, srAct_mul, hpr_xP, srAct_zero_right, srAct_zero_right,
      srAct_mul, srAct_mul, hpr_yP, srAct_zero_right, srAct_zero_right] at h
    simpa using h

/-- `ν' k` vanishes on `sInc R n x` for every `k : Fin 3` and every `x ∈ L_{n+1}`. -/
private lemma succRow_av_sInc {n : ℕ} (k : Fin 3) (x : (graphMod R false (n + 1)).M) :
    srAct R (av (withPin := false) R k) (sInc R n x) = 0 := by
  have hsum_c : srAct R (av (withPin := false) R k)
      (∑ j : Fin 4, sPt0 (n := n) R (.r1c j)
        (fun _ ↦ (x 3).1 ⟨r1Dim0_3 (n + 1) + j.1, by simp [graphDim0]⟩)) = 0 := by
    rw [srAct_sum_right]; exact Finset.sum_eq_zero fun j _ ↦ succRow_av_r1c R j _ k
  have hq_kill : srAct R (av (withPin := false) R k) (sPt0 (n := n) R .r1q (sInc0 R n x .r1q)) = 0 :=
    succRow_vert4_eq_zero R (p := 1) (by decide)
      (by simpa [P1Label.deg] using succRow_smul_pA_mem R (.abv 2 k) rfl (sPt0_mem R .r1q _ (by decide)))
      (succRow_smul_pA_cut R (.abv 2 k) rfl _)
  rw [show srAct R (av R k) (sInc R n x) = srAct R (av R k) (srAct R (eP1 R 3) (sInc R n x)) from
    (succRow_smul_pA_cutIn R (.abv 2 k) rfl (sInc R n x)).symm]
  have hcut : ∀ (extra : (succRow R false n).M),
      srAct R (eP1 R 3) (sInc R n x) = extra +
        (∑ j : Fin 4, sPt0 (n := n) R (.r1c j) (fun _ ↦ (x 3).1 ⟨r1Dim0_3 (n + 1) + j.1, by simp [graphDim0]⟩)) +
        sPt0 (n := n) R .r1q (sInc0 R n x .r1q) →
      srAct R (av R k) extra = 0 →
      srAct R (av R k) (srAct R (eP1 R 3) (sInc R n x)) = 0 := fun extra heq hex ↦ by
    rw [heq, srAct_add_right, srAct_add_right, hex, hsum_c, hq_kill, add_zero, add_zero]
  have r0_sum_c : ∀ i : SuccIdx,
      r0 (∑ j : Fin 4, sPt0 (n := n) R (.r1c j) (fun _ ↦ (x 3).1 ⟨r1Dim0_3 (n + 1) + j.1, by simp [graphDim0]⟩)) i =
      match i with | .r1c j => fun _ ↦ (x 3).1 ⟨r1Dim0_3 (n + 1) + j.1, by simp [graphDim0]⟩ | _ => 0 := by
    intro i; rw [Fin.sum_univ_four]; simp only [r0_add, r0_sPt0]
    cases i with | r1c j => fin_cases j <;> simp | _ => simp
  have r1_sum_c : ∀ i : SuccIdx,
      r1 (∑ j : Fin 4, sPt0 (n := n) R (.r1c j) (fun _ ↦ (x 3).1 ⟨r1Dim0_3 (n + 1) + j.1, by simp [graphDim0]⟩)) i = 0 := by
    intro i; rw [Fin.sum_univ_four]; simp only [r1_add, r1_sPt0, add_zero]
  cases n with
  | zero =>
    obtain ⟨hu0, hu1⟩ := succRow_av_zero_extra R k
    refine hcut ((x 3).1 0 • (sPt0 R (.r1a 0) (fun _ ↦ 1) + sPt0 R (.r1b 1) (fun _ ↦ 1)) +
        (x 3).1 1 • (sPt0 R (.r1a 1) (fun _ ↦ 1) + sPt0 R (.r1b 2) (fun _ ↦ 1))) ?_
      (by rw [srAct_add_right, srAct_smul_right, srAct_smul_right, hu0, hu1, smul_zero, smul_zero, add_zero])
    refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    rw [succRow_r0_idem, r0_sInc, r0_add, r0_add, r0_add, r0_smul, r0_smul, r0_sum_c, r0_sPt0]
    cases i with
    | r1a j | r1b j => fin_cases j <;> funext m <;> simp [sInc0, SuccIdx.vert, r0_add, r0_sPt0]
    | r1c j => fin_cases j <;> funext m <;> simp [sInc0, SuccIdx.vert, r0_add, r0_sPt0]
    | _ => funext m; simp [sInc0, SuccIdx.vert, r0_add, r0_sPt0]
  | succ n =>
    cases n with
    | zero =>
      refine hcut ((x 3).1 0 • (sPt0 R (.r1a 0) (fun _ ↦ 1) + sPt0 R (.r1b 2) (fun _ ↦ 1))) ?_
        (by rw [srAct_smul_right, succRow_av_one_extra R k, smul_zero])
      refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
      rw [succRow_r0_idem, r0_sInc, r0_add, r0_add, r0_smul, r0_sum_c, r0_sPt0]
      cases i with
      | r1a j | r1b j => fin_cases j <;> funext m <;> simp [sInc0, SuccIdx.vert, r0_add, r0_sPt0]
      | r1c j => fin_cases j <;> funext m <;> simp [sInc0, SuccIdx.vert, r0_add, r0_sPt0]
      | _ => funext m; simp [sInc0, SuccIdx.vert, r0_add, r0_sPt0]
    | succ m =>
      refine hcut 0 ?_ (srAct_zero_right R _)
      refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [succRow_r0_idem, r0_sInc, r0_add, r0_add, r0_zero, zero_add, r0_sum_c, r0_sPt0]
        cases i <;> simp [sInc0, SuccIdx.vert]
      · rw [succRow_r1_idem, r1_sInc, r1_add, r1_add, r1_zero, zero_add, r1_sum_c, r1_sPt0, add_zero]
        cases i <;> simp [SuccIdx.vert, sInc1]

/-- Right action shorthand on `graphMod R false m`. -/
private abbrev gmAct {m : ℕ} (a : (p1Alg R false).A) (x : (graphMod R false m).M) :
    (graphMod R false m).M :=
  (graphMod R false m).rmodule.smul (op a) x

private lemma gmAct_pA {m : ℕ} (l : P1Label) (hl : l.isPin = false) (x : (graphMod R false m).M) :
    gmAct R (pA (withPin := false) R l hl) x = (graphRaw R m).labelEnd l x := by
  change ((graphRaw R m).action false (pA R l hl)).unop x = _
  rw [(graphRaw R m).action_pA false l hl]

private lemma graphRaw_act_aq0_at {n : ℕ} (k : Fin 3) (a : R) :
    ((graphRaw R n).action false (at_ R * aq0 R k)).unop (rawAt R 4 (fun _ ↦ a) 0) =
      rawAt R 6 (fun j ↦ if j.1 = n + k.1 then -a else 0) 0 := by
  rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, at_, aq0,
    (graphRaw R n).action_pA false, (graphRaw R n).action_pA false,
    rawAt_labelEnd_deg0 R .t rfl, rawAt_labelEnd_deg0 R (.q 0 k) rfl]
  simp [graphAct00, graphAct11, mkLM]

private lemma graphRaw_act_aq1_at {n : ℕ} (k : Fin 3) (a : R) :
    ((graphRaw R n).action false (at_ R * aq1 R k)).unop (rawAt R 4 (fun _ ↦ a) 0) =
      rawAt R 6 (fun j ↦ if j.1 = k.1 then a else 0) 0 := by
  rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, at_, aq1,
    (graphRaw R n).action_pA false, (graphRaw R n).action_pA false,
    rawAt_labelEnd_deg0 R .t rfl, rawAt_labelEnd_deg0 R (.q 1 k) rfl]
  simp [graphAct00, graphAct11, mkLM]

private lemma rawAt_elim0 {n : ℕ} (v : Fin 8) (h : graphDim0 n v = 0)
    (f : Fin (graphDim0 n v) → R) (a1 : Fin (graphDim1 n v) → R) :
    rawAt R v f a1 = rawAt R v 0 a1 := by
  congr 1; funext j; exact absurd j.2 (by omega)

private lemma rawAt_elim1 {n : ℕ} (v : Fin 8) (h : graphDim1 n v = 0)
    (a0 : Fin (graphDim0 n v) → R) (f : Fin (graphDim1 n v) → R) :
    rawAt R v a0 f = rawAt R v a0 0 := by
  congr 1; funext j; exact absurd j.2 (by omega)

private lemma rawAt_labelEnd_eq {n : ℕ} (l : P1Label) (v : Fin 8)
    (a0 : Fin (graphDim0 n v) → R) (a1 : Fin (graphDim1 n v) → R) :
    (graphRaw R n).labelEnd l (rawAt R v a0 a1) =
      if hv : v = l.tgt then
        if h0 : l.deg = 0 then
          rawAt R l.src (graphAct00 R n l h0 (hv ▸ a0)) (graphAct11 R n l h0 (hv ▸ a1))
        else if h1 : l.deg = -1 then
          rawAt R l.src (graphAct10 R n l h1 (hv ▸ a1)) 0
        else 0
      else 0 := by
  by_cases hv : v = l.tgt
  · subst hv; rw [dite_eq_left rfl]
    by_cases h0 : l.deg = 0
    · rw [dite_eq_left h0]; exact rawAt_labelEnd_deg0 R l h0 a0 a1
    · by_cases h1 : l.deg = -1
      · rw [dite_eq_right h0, dite_eq_left h1]; exact rawAt_labelEnd_degNeg1 R l h1 a0 a1
      · rw [dite_eq_right h0, dite_eq_right h1]
        rw [graphRaw_labelEnd_eq_zero' R n l (fun h ↦ (h0 h).elim) (fun h ↦ (h1 h).elim)]; rfl
  · rw [dite_eq_right hv]
    funext w; by_cases hw : w = l.src
    · subst hw; rw [(graphRaw R n).labelEnd_apply_self]
      have hz : rawAt R v a0 a1 l.tgt = 0 := by simp [rawAt, Ne.symm hv]
      rw [hz]; split_ifs <;> simp
    · rw [(graphRaw R n).labelEnd_apply_ne hw]; rfl

private lemma graphRaw_act_succH1_r0q (m : ℕ) (v : Fin (graphDim1 (m + 2) 0) → R) :
    (((graphRaw R (m + 2)).action false (succH1_r0q R)).unop (rawAt R 0 0 v) 6).1 =
      fun j ↦ if h : 2 ≤ j.1 ∧ j.1 ≤ m + 2 then v ⟨m + 2 - j.1, by simp [graphDim1]; omega⟩ else 0 := by
  unfold succH1_r0q spa0 spa1
  simp only [map_add, map_sub, map_neg, MulOpposite.unop_add, MulOpposite.unop_sub,
    MulOpposite.unop_neg, P1ZeroDiffRaw.action_mul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.comp_apply, aV, graphRaw_act_vz_zero,
    LinearMap.zero_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
    Prod.fst_add, Prod.fst_sub, Prod.fst_neg, Prod.fst_zero, add_zero, sub_zero]
  rw [graphRaw_act_abvR0_ne0 R (m + 2) 1 (by decide),
    graphRaw_act_abvR0_ne0 R (m + 2) 2 (by decide)]
  simp only [LinearMap.zero_apply, map_zero, Pi.zero_apply, Prod.fst_zero, add_zero]
  cases m with
  | zero =>
    simp only [yP, xP, ah1, ah0, xR, aa, aaR, abR, ar2, at_, aq0, aq1,
      (graphRaw R 2).action_pA false]
    simp only [rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
      ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero]
    funext j; fin_cases j <;> simp [rawAt, graphAct00, graphAct11, graphAct10, mkLM, dualMulX, dualMulY]
  | succ m =>
    have hah0 : ((graphRaw R (m + 3)).action false (ah0 (withPin := false) R)).unop = 0 :=
      graphRaw_act_zero_of_label R (m + 3) .h0 rfl
        (graphRaw_labelEnd_eq_zero' R (m + 3) .h0 (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))
    simp only [hah0, LinearMap.zero_apply, map_zero, neg_zero, zero_add, add_zero]
    simp only [yP, xP, ah1, xR, aaR, abR, ar2, at_, aq0, aq1, (graphRaw R (m + 3)).action_pA false]
    simp only [rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
      ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero]
    funext j
    simp only [rawAt, ↓reduceDIte, graphAct00, graphAct11, graphAct10, mkLM, dualMulX, dualMulY,
      LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, Fin.val_two, add_zero,
      ↓reduceIte, Fin.val_succ, Fin.val_castSucc]
    by_cases h1 : 3 ≤ j.1 ∧ j.1 ≤ m + 2 <;> by_cases h2 : j.1 = m + 3 <;>
      by_cases h3 : j.1 = 2 <;> by_cases h4 : 2 ≤ j.1 ∧ j.1 ≤ m + 1 + 2
    all_goals simp [h1, h2, h3, h4]
    all_goals first | omega | rfl | exact congrArg v (Fin.ext (by simp only [Fin.val_mk, Fin.val_succ, Fin.val_castSucc]; omega))

private lemma graphRaw_act_iota1_r1q (m : ℕ) (v : Fin (graphDim1 (m + 2) 0) → R) :
    (((graphRaw R (m + 2)).action false (iota1_r1q R)).unop (rawAt R 0 0 v) 7).1 =
      match m with
      | 0 => 0
      | m' + 1 => fun j ↦
        if h : 3 ≤ j.1 ∧ j.1 ≤ m' + 3 ∧ (m' + 3 - j.1) % 2 = 1 then
          v ⟨(m' + 3 - j.1) / 2, by simp [graphDim1]; omega⟩
        else 0 := by
  unfold iota1_r1q tele3
  simp only [map_add, map_sub, MulOpposite.unop_add, MulOpposite.unop_sub,
    P1ZeroDiffRaw.action_mul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, aq1R, graphRaw_act_qR_zero, LinearMap.zero_apply]
  rw [graphRaw_act_abvR1_ne3 R (m + 2) 0 (by decide),
    graphRaw_act_abvR1_ne3 R (m + 2) 1 (by decide),
    graphRaw_act_abvR1_ne3 R (m + 2) 2 (by decide)]
  simp only [LinearMap.zero_apply, map_zero, sub_zero, zero_sub, Pi.neg_apply, Prod.fst_neg,
    aiota01, (graphRaw R (m + 2)).action_pA false]
  rw [rawAt_labelEnd_deg0 R .iota01 rfl]
  cases m with
  | zero =>
    rw [map_zero, show graphAct11 R 2 .iota01 rfl v = 0 from Subsingleton.elim _ _,
      rawAt_zero (n := 2) R, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero, map_zero]
    simp
  | succ m' =>
    simp only [xR, ar2, yQ, abR, at_, aq1, (graphRaw R (m' + 3)).action_pA false]
    simp only [rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
      ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero]
    funext j
    simp only [Pi.add_apply, Prod.fst_add, Pi.neg_apply, Prod.fst_neg, rawAt, ↓reduceDIte,
      graphAct00, graphAct11, graphAct10, mkLM, dualMulX, polyMulY, LinearMap.id_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.val_two, Fin.val_castSucc, ↓reduceIte]
    by_cases h0 : j.1 = 0 <;> by_cases h3 : j.1 = 3 <;>
      by_cases h1 : 3 ≤ j.1 - 1 ∧ j.1 - 1 ≤ m' + 2 <;>
      by_cases h2 : 3 ≤ j.1 ∧ j.1 ≤ m' + 3 ∧ (m' + 3 - j.1) % 2 = 1 <;>
      by_cases hp : m' % 2 = 1
    all_goals simp [rawAt, h0, h3, h1, h2, hp, Nat.lt_irrefl]
    all_goals first | omega | rfl | (simp only [neg_neg, sub_zero, zero_sub, add_zero, zero_add]; exact congrArg v (Fin.ext (by simp only [Fin.val_mk]; omega))) |
      (split_ifs <;> first | omega | (try simp only [Fin.lt_def, Fin.val_zero] at *; omega) | (simp only [neg_neg, sub_zero, zero_sub, add_zero, zero_add]; exact congrArg v (Fin.ext (by simp only [Fin.val_mk]; omega))) | (simp; done))
    all_goals try simp only [neg_neg, sub_zero, zero_sub, add_zero, zero_add]
    all_goals first | rfl | exact congrArg v (Fin.ext (by simp only [Fin.val_mk]; omega))

private lemma graphRaw_act_iota01_r0q (m : ℕ) (v : Fin (graphDim1 (m + 2) 0) → R) :
    (((graphRaw R (m + 2)).action false (iota01_r0q R)).unop (rawAt R 0 0 v) 6).1 =
      fun j ↦ if h : 2 ≤ j.1 ∧ j.1 ≤ m + 2 ∧ (m + 2 - j.1) % 2 = 1 then
        v ⟨(m + 2 - j.1) / 2, by simp [graphDim1]; omega⟩
      else 0 := by
  unfold iota01_r0q
  simp only [map_add, map_sub, MulOpposite.unop_add, MulOpposite.unop_sub,
    P1ZeroDiffRaw.action_mul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, aV, graphRaw_act_vz_zero, LinearMap.zero_apply, map_zero,
    sub_zero, add_zero, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.fst_sub]
  rw [graphRaw_act_abvR0_ne0 R (m + 2) 1 (by decide),
    graphRaw_act_abvR0_ne0 R (m + 2) 2 (by decide)]
  simp only [LinearMap.zero_apply, map_zero, add_zero, Pi.zero_apply, Prod.fst_zero]
  cases m with
  | zero =>
    simp only [aiota01, aiota00, aiotaR0, yR, ar2, aaR, abR, ab, at_, aq0, aq1,
      (graphRaw R 2).action_pA false]
    simp only [rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
      ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero]
    funext j; fin_cases j <;> simp [graphAct11, graphAct10, graphAct00, mkLM, rawAt]
  | succ m' =>
    have hab2 : ((graphRaw R (m' + 3)).action false (ab (withPin := false) R 2)).unop = 0 :=
      graphRaw_act_zero_of_label R (m' + 3) (.abv 1 2) rfl
        (graphRaw_labelEnd_eq_zero' R (m' + 3) (.abv 1 2) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by simp [P1Label.deg] at h))
    rw [hab2]; simp only [LinearMap.zero_apply, map_zero, add_zero]
    simp only [aiota01, aiota00, yR, ar2, aaR, abR, at_, aq0, aq1, (graphRaw R (m' + 3)).action_pA false]
    simp only [rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
      ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero]
    funext j
    simp only [rawAt, ↓reduceDIte, graphAct00, graphAct11, graphAct10, mkLM, dualMulY,
      LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, Fin.val_two, Fin.val_succ,
      add_zero, ↓reduceIte, Pi.zero_apply, Prod.fst_zero, sub_zero, add_zero]
    by_cases h1 : 3 ≤ j.1 ∧ j.1 ≤ m' + 2 <;> by_cases h2 : j.1 = m' + 3 <;>
      by_cases h3 : j.1 = 2 <;> by_cases h4 : 2 ≤ j.1 ∧ j.1 ≤ m' + 1 + 2 ∧ (m' + 1 + 2 - j.1) % 2 = 1
    all_goals simp [h1, h2, h3, h4]
    all_goals first | omega | rfl |
      (split_ifs <;> first | omega | simp | exact congrArg v (Fin.ext (by simp only [Fin.val_mk]; omega)))

private lemma graphRaw_act_iota00_r0q (m : ℕ) (v : Fin (m + 2) → R) :
    ((((graphRaw R (m + 2)).action false (iota00_r0q_x R)).unop (rawAt R 0 0 (fun j ↦ v j.castSucc)) 6).1 +
     (((graphRaw R (m + 2)).action false (-(iotaB2Y R * at_ R * aq1 R 2))).unop
       (rawAt R 0 0 (fun j ↦ v j.succ)) 6).1) =
      fun j ↦ if h : 2 ≤ j.1 ∧ j.1 ≤ m + 2 ∧ (m + 2 - j.1) % 2 = 0 then
        v ⟨(m + 2 - j.1) / 2, by omega⟩
      else 0 := by
  unfold iota00_r0q_x iotaB2Y
  simp only [map_add, map_sub, map_neg, MulOpposite.unop_add, MulOpposite.unop_sub,
    MulOpposite.unop_neg, P1ZeroDiffRaw.action_mul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.neg_apply, LinearMap.comp_apply, aV, graphRaw_act_vz_zero,
    graphRaw_act_iotaRX_zero, LinearMap.zero_apply, map_zero, sub_zero, add_zero,
    Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Prod.fst_add, Prod.fst_sub, Prod.fst_neg]
  rw [graphRaw_act_abvR0_ne0 R (m + 2) 1 (by decide),
    graphRaw_act_abvR0_ne0 R (m + 2) 2 (by decide)]
  simp only [LinearMap.zero_apply, map_zero, add_zero, Pi.zero_apply, Prod.fst_zero]
  cases m with
  | zero =>
    simp only [aiota00, aiota01, aiotaRY, yR, ar2, aaR, abR, ab, at_, aq0, aq1,
      (graphRaw R 2).action_pA false]
    simp only [rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
      ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero]
    funext j; fin_cases j <;> simp [graphAct11, graphAct10, graphAct00, mkLM, rawAt]
  | succ m' =>
    have hab2 : ((graphRaw R (m' + 3)).action false (ab (withPin := false) R 2)).unop = 0 :=
      graphRaw_act_zero_of_label R (m' + 3) (.abv 1 2) rfl
        (graphRaw_labelEnd_eq_zero' R (m' + 3) (.abv 1 2) (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by simp [P1Label.deg] at h))
    rw [hab2]; simp only [LinearMap.zero_apply, map_zero, sub_zero]
    simp only [aiota00, aiota01, yR, ar2, aaR, abR, at_, aq0, aq1, (graphRaw R (m' + 3)).action_pA false]
    simp only [rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
      ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero]
    funext j
    simp only [rawAt, ↓reduceDIte, graphAct00, graphAct11, graphAct10, mkLM, dualMulY,
      LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_zero, Fin.val_two, Fin.val_succ,
      Fin.val_castSucc, add_zero, ↓reduceIte, Pi.add_apply, Pi.zero_apply, Prod.fst_zero, sub_zero]
    by_cases h1 : 3 ≤ j.1 ∧ j.1 ≤ m' + 2 <;> by_cases h2 : j.1 = m' + 3 <;>
      by_cases h3 : j.1 = 2 <;> by_cases h4 : 2 ≤ j.1 ∧ j.1 ≤ m' + 1 + 2 ∧ (m' + 1 + 2 - j.1) % 2 = 0
    all_goals simp [h1, h2, h3, h4]
    all_goals first | omega | rfl |
      (split_ifs <;> first | omega | simp | exact congrArg v (Fin.ext (by simp only [Fin.val_mk]; omega)))

set_option maxHeartbeats 800000 in
/-- For any `l : P1Label` with `l.isPin = false` and `l.deg = 0`, `sProj` intertwines the action
of `pA l` on `sInc x` with the action of `pA l` on `x` (plus computes `sHom` explicitly). -/
private lemma sProj_srAct_sInc_deg0 {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = 0)
    (x : (graphMod R false (n + 1)).M) :
    sProj R n (srAct R (pA (withPin := false) R l hl) (sInc R n x)) =
      gmAct R (pA (withPin := false) R l hl) x := by
  have hsingle_r0 : ∀ (A : SMat (withPin := false) R)
      (hA : p1SuccLabelImg R false (p1SuccNu R false) l = sToUMat R false A) (i : SuccIdx),
      r0 (srAct R (pA (withPin := false) R l hl) (sInc R n x)) i = (evalMat R A (sInc R n x) i i.base).1 :=
    fun A hA i ↦ evalMat_r0 R l hl A hA (sInc R n x) i
  have hsingle_r1 : ∀ (A : SMat (withPin := false) R)
      (hA : p1SuccLabelImg R false (p1SuccNu R false) l = sToUMat R false A) (i : SuccIdx),
      r1 (srAct R (pA (withPin := false) R l hl) (sInc R n x)) i = (evalMat R A (sInc R n x) i i.base).2 :=
    fun A hA i ↦ evalMat_r1 R l hl A hA (sInc R n x) i
  -- Check vertex-by-vertex: for `v ≠ l.src`, both sides vanish!
  funext v
  by_cases hv : v = l.src
  · subst hv
    rw [gmAct_pA, (graphRaw R (n + 1)).labelEnd_apply_self, dif_pos hd]
    cases l with
    | kron b isX =>
      fin_cases b
      · dsimp only [Fin.isValue, Fin.zero_eta] at *; cases isX with
        | false =>
          ext j
          · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rcases n with _ | _ <;> try exact Fin.elim0 j
            dsimp only; rw [hsingle_r0 (succYP R) rfl]; unfold succYP
            rw [evalMat_single, if_pos rfl, row_ent_eq_rawAt, r0_sInc, r1_sInc,
              rawAt_elim1 R 0 rfl, show sInc0 R 0 x .p0y = 0 from rfl, rawAt_zero]
            simp [graphAct00]
          · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rcases n with _ | _ | m <;> try exact Fin.elim0 j
            dsimp only; rw [hsingle_r1 (succYP R) rfl]; unfold succYP
            rw [evalMat_single, if_pos rfl, eP1, (graphRaw R (m + 2)).action_vertexIdempotent,
              row_ent_eq_rawAt, r0_sInc, r1_sInc]
            dsimp only [P1V.toFin, P1V.of]
            rw [rawAt_projV, rawAt_projV]; simp [rawAt, sInc1, graphAct11, dualMulY]
        | true =>
          ext j
          · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rcases n with _ | _ <;> try exact Fin.elim0 j
            dsimp only; rw [hsingle_r0 (succXP R) rfl]; unfold succXP
            rw [evalMat_single, if_pos rfl, row_ent_eq_rawAt, r0_sInc, r1_sInc,
              rawAt_elim1 R 0 rfl, show sInc0 R 0 x .p0x = 0 from rfl, rawAt_zero]
            simp [graphAct00]
          · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rcases n with _ | _ | m <;> try exact Fin.elim0 j
            dsimp only; rw [hsingle_r1 (succXP R) rfl]; unfold succXP
            rw [evalMat_single, if_pos rfl, eP1, (graphRaw R (m + 2)).action_vertexIdempotent,
              row_ent_eq_rawAt, r0_sInc, r1_sInc]
            dsimp only [P1V.toFin, P1V.of]
            rw [rawAt_projV, rawAt_projV]; simp [rawAt, sInc1, graphAct11, dualMulX]
      · dsimp only [Fin.isValue, Fin.mk_one] at *; cases isX with
        | false =>
          ext j
          · have hr1a : ∀ k : Fin 3, r0 (srAct R (yR R) (sInc R n x)) (.r1a k) =
                match k with | 0 => 0 | 1 => sInc0 R n x (.r0a 0) | 2 => sInc0 R n x (.r0a 1) := by
              intro k; rw [evalMat_r0 R (.kron 1 false) rfl (succYR R) rfl]; unfold succYR
              simp only [evalMat_add, evalMat_sum, evalMat_single, Fin.sum_univ_two, Fin.sum_univ_three]
              fin_cases k <;> simp [eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of,
                row_ent_eq_rawAt, r0_sInc, rawAt_projV, rawAt]
            have hr1c : ∀ k : Fin 4, r0 (srAct R (yR R) (sInc R n x)) (.r1c k) =
                match k with
                | 0 => 0 | 1 => sInc0 R n x (.r0c 0) | 2 => sInc0 R n x (.r0c 1) | 3 => sInc0 R n x (.r0c 2) := by
              intro k; rw [evalMat_r0 R (.kron 1 false) rfl (succYR R) rfl]; unfold succYR
              simp only [evalMat_add, evalMat_sum, evalMat_single, Fin.sum_univ_two, Fin.sum_univ_three]
              fin_cases k <;> simp [eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of,
                row_ent_eq_rawAt, r0_sInc, rawAt_projV, rawAt]
            dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rcases n with _ | _ | _ | m <;> fin_cases j <;>
              simp [hr1a, hr1c, sInc0, graphAct00, graphDim0, mkLM, r1Dim0_2, r1Dim0_3]
          · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rcases n with _ | _ | _ | m <;> try exact Fin.elim0 j
            dsimp only; rw [evalMat_r0 R (.kron 1 false) rfl (succYR R) rfl]; unfold succYR
            simp only [evalMat_add, evalMat_sum, evalMat_single, Fin.sum_univ_two, Fin.sum_univ_three,
              reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add, Pi.zero_apply, Prod.fst_zero,
              zero_add, add_zero, map_neg, MulOpposite.unop_neg, P1ZeroDiffRaw.action_mul, aq1R,
              graphRaw_act_qR_zero, LinearMap.zero_comp, LinearMap.zero_apply, map_zero, neg_zero]
            rw [row_ent_eq_rawAt, r0_sInc, r1_sInc, yQ, (graphRaw R (m + 3)).action_pA false,
              rawAt_labelEnd_deg0 R (.kron 2 false) rfl, rawAt_projV]
            have hj : j.1 < m + 1 := j.2
            simp only [rawAt, ↓reduceDIte, sInc0, graphAct00, graphAct11, polyMulY, dualMulY, mkLM,
              LinearMap.coe_mk, AddHom.coe_mk, Fin.lt_def, Fin.val_zero, Fin.val_mk, Fin.val_succ,
              P1Label.tgt]
            rw [dite_eq_left (by omega), dite_eq_left (by omega)]
            exact congrArg ((x 2).2) (Fin.ext (by simp only [Fin.val_succ, Fin.val_mk]; omega))
        | true =>
          ext j
          · have hr1a : ∀ k : Fin 3, r0 (srAct R (xR R) (sInc R n x)) (.r1a k) =
                match k with | 0 => sInc0 R n x (.r0a 0) | 1 => sInc0 R n x (.r0a 1) | 2 => 0 := by
              intro k; rw [evalMat_r0 R (.kron 1 true) rfl (succXR R) rfl]; unfold succXR
              simp only [evalMat_add, evalMat_sum, evalMat_single, Fin.sum_univ_two, Fin.sum_univ_three]
              fin_cases k <;> simp [eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of,
                row_ent_eq_rawAt, r0_sInc, rawAt_projV, rawAt]
            have hr1c : ∀ k : Fin 4, r0 (srAct R (xR R) (sInc R n x)) (.r1c k) =
                match k with
                | 0 => sInc0 R n x (.r0c 0) | 1 => sInc0 R n x (.r0c 1) | 2 => sInc0 R n x (.r0c 2) | 3 => 0 := by
              intro k; rw [evalMat_r0 R (.kron 1 true) rfl (succXR R) rfl]; unfold succXR
              simp only [evalMat_add, evalMat_sum, evalMat_single, Fin.sum_univ_two, Fin.sum_univ_three]
              fin_cases k <;> simp [eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of,
                row_ent_eq_rawAt, r0_sInc, rawAt_projV, rawAt]
            dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rcases n with _ | _ | _ | m <;> fin_cases j <;>
              simp [hr1a, hr1c, sInc0, graphAct00, graphDim0, mkLM, r1Dim0_2, r1Dim0_3]
          · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rcases n with _ | _ | _ | m <;> try exact Fin.elim0 j
            dsimp only; rw [evalMat_r0 R (.kron 1 true) rfl (succXR R) rfl]; unfold succXR
            simp only [evalMat_add, evalMat_sum, evalMat_single, Fin.sum_univ_two, Fin.sum_univ_three,
              reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add, Pi.zero_apply, Prod.fst_zero,
              zero_add, add_zero, map_neg, MulOpposite.unop_neg, P1ZeroDiffRaw.action_mul, aq0R, aVR,
              graphRaw_act_qR_zero, graphRaw_act_vzR_zero, LinearMap.zero_comp, LinearMap.zero_apply,
              map_zero, neg_zero]
            rw [row_ent_eq_rawAt, r0_sInc, r1_sInc, xQ, (graphRaw R (m + 3)).action_pA false,
              rawAt_labelEnd_deg0 R (.kron 2 true) rfl, rawAt_projV]
            have hj : j.1 < m + 1 := j.2
            simp [rawAt, sInc0, graphAct00, graphAct11, polyMulX, dualMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs <;> first | omega | exact congrArg ((x 2).2) (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_mk]; omega))
      · cases isX with
        | false =>
          ext j
          · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rw [hsingle_r0 (succYQ R) rfl, hsingle_r0 (succYQ R) rfl]; unfold succYQ
            simp only [evalMat_single, reduceCtorEq, ↓reduceIte, eP1, P1ZeroDiffRaw.action_vertexIdempotent,
              P1V.toFin, P1V.of, row_ent_eq_rawAt, r0_sInc, rawAt_projV, rawAt, ↓reduceDIte, sInc0,
              Prod.fst_zero, Pi.zero_apply, ite_self, zero_add, add_zero, graphAct00, polyMulY,
              polyMulX, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_right_iff]
            simp
          · exact Fin.elim0 j
        | true =>
          ext j
          · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
            rw [hsingle_r0 (succXQ R) rfl, hsingle_r0 (succXQ R) rfl]; unfold succXQ
            simp only [evalMat_single, reduceCtorEq, ↓reduceIte, eP1, P1ZeroDiffRaw.action_vertexIdempotent,
              P1V.toFin, P1V.of, row_ent_eq_rawAt, r0_sInc, rawAt_projV, rawAt, ↓reduceDIte, sInc0,
              Prod.fst_zero, Pi.zero_apply, ite_self, zero_add, add_zero, graphAct00, polyMulY,
              polyMulX, LinearMap.coe_mk, AddHom.coe_mk]
            simp
          · exact Fin.elim0 j
    | abv w k =>
      fin_cases w
      · ext j
        · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
          rw [hsingle_r0 (succA R k) rfl]; unfold succA
          rw [evalMat_single, if_pos rfl, eP1, (graphRaw R n).action_vertexIdempotent,
            row_ent_eq_rawAt, r0_sInc]; dsimp only [P1V.toFin, P1V.of]; rw [rawAt_projV, rawAt_projV]
          rcases n with _ | _ | _ <;> simp [rawAt, sInc0, graphAct00, mkLM] <;> try split_ifs <;> try rfl
        · exact Fin.elim0 j
      · ext j
        · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
          rw [hsingle_r0 (succB R k) rfl]; unfold succB
          rw [evalMat_single, if_pos rfl, eP1, (graphRaw R n).action_vertexIdempotent,
            row_ent_eq_rawAt, r0_sInc]; dsimp only [P1V.toFin, P1V.of]; rw [rawAt_projV, rawAt_projV]
          rcases n with _ | _ | _ <;> simp [rawAt, sInc0, graphAct00, mkLM] <;> try split_ifs <;> try rfl
        · exact Fin.elim0 j
      · dsimp only [Fin.isValue, Fin.reduceFinMk] at *
        rw [show srAct R (pA R (.abv 2 k) hl) (sInc R n x) = 0 from succRow_av_sInc R k x, map_zero, gm_zero]
        ext j <;> simp [graphAct00, graphAct11]
    | c k =>
      ext j
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rw [hsingle_r0 (succC R k) rfl]; unfold succC
        rw [evalMat_single, if_pos rfl, eP1, (graphRaw R n).action_vertexIdempotent,
          row_ent_eq_rawAt, r0_sInc]; dsimp only [P1V.toFin, P1V.of]; rw [rawAt_projV, rawAt_projV]
        simp [rawAt, sInc0, graphAct00, mkLM]
      · exact Fin.elim0 j
    | mn w =>
      ext j
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        fin_cases w
        · rw [hsingle_r0 (succM R) rfl]; unfold succM
          rw [evalMat_single, if_pos rfl, P1ZeroDiffRaw.action_mul, aM, graphRaw_act_mn_zero]; simp [graphAct00]
        · rw [hsingle_r0 (succN R) rfl]; unfold succN
          rw [evalMat_single, if_pos rfl, P1ZeroDiffRaw.action_mul, aN, graphRaw_act_mn_zero]; simp [graphAct00]
      · exact Fin.elim0 j
    | t =>
      ext j
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rw [hsingle_r0 (succT R) rfl]; unfold succT
        rw [evalMat_single, if_pos rfl, row_ent_eq_rawAt, r0_sInc, r1_sInc, at_,
          (graphRaw R n).action_pA false, rawAt_labelEnd_deg0 R .t rfl, rawAt_projV]
        simp [rawAt, sInc0, graphAct00]
      · exact Fin.elim0 j
    | g =>
      ext j
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rw [hsingle_r0 (succG R) rfl]; unfold succG
        rw [evalMat_single, if_pos rfl, row_ent_eq_rawAt, r0_sInc, r1_sInc, ag,
          (graphRaw R n).action_pA false, rawAt_labelEnd_deg0 R .g rfl, rawAt_projV]
        simp [rawAt, sInc0, graphAct00]
      · exact Fin.elim0 j
    | q w k =>
      fin_cases w
      · ext j
        · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
          rw [hsingle_r0 (succQ0 R k) rfl]; unfold succQ0
          rw [evalMat_single, if_pos rfl, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, aq0, yQ, (graphRaw R n).action_pA false,
            (graphRaw R n).action_pA false, rawAt_labelEnd_deg0 R (.q 0 k) rfl,
            rawAt_labelEnd_deg0 R (.kron 2 false) rfl, rawAt_projV]
          have hk : k.1 < 3 := k.2
          simp [rawAt, sInc0, graphAct00, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs with h1 h2 h3
          all_goals simp only [Fin.lt_def, Fin.val_zero] at *
          all_goals try omega
        · exact Fin.elim0 j
      · ext j
        · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
          rw [hsingle_r0 (succQ1 R k) rfl]; unfold succQ1
          rw [evalMat_single, if_pos rfl, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, aq1, xQ, (graphRaw R n).action_pA false,
            (graphRaw R n).action_pA false, rawAt_labelEnd_deg0 R (.q 1 k) rfl,
            rawAt_labelEnd_deg0 R (.kron 2 true) rfl, rawAt_projV]
          simp [rawAt, sInc0, graphAct00, polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs <;> first | omega | rfl | exact congrArg (fun a ↦ -(x 5).1 a) (Fin.ext rfl) | exact congrArg ((x 5).1) (Fin.ext rfl)
        · exact Fin.elim0 j
    | vz w k =>
      fin_cases w
      · ext j
        · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
          rw [hsingle_r0 (succV R k) rfl]; unfold succV
          rw [evalMat_single, if_pos rfl, P1ZeroDiffRaw.action_mul, aV, graphRaw_act_vz_zero]; simp [graphAct00]
        · exact Fin.elim0 j
      · ext j
        · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
          rw [hsingle_r0 (succZ R k) rfl]; unfold succZ
          rw [evalMat_single, if_pos rfl, P1ZeroDiffRaw.action_mul, aZ, graphRaw_act_vz_zero]; simp [graphAct00]
        · exact Fin.elim0 j
    | h1 =>
      ext j
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rcases n with _ | _ | m
        · fin_cases j
          · dsimp only; rw [evalMat_r0 R .h1 rfl (succH1 R) rfl]; unfold succH1
            simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
              Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
              row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, graphAct00, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
            unfold pa0; simp only [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, xP, ah1, xR, aa,
              (graphRaw R 0).action_pA false]
            rw [rawAt_labelEnd_deg0 R (.kron 0 true) rfl, rawAt_labelEnd_deg0 R .h1 rfl,
              rawAt_labelEnd_deg0 R (.kron 1 true) rfl, rawAt_labelEnd_deg0 R (.abv 0 0) rfl]
            simp [rawAt, graphAct00, polyMulX, mkLM]; rfl
          · simp [evalMat_r0 R .h1 rfl (succH1 R) rfl, succH1, evalMat_add, evalMat_single, graphAct00, mkLM]
          · simp [evalMat_r0 R .h1 rfl (succH1 R) rfl, succH1, evalMat_add, evalMat_single, graphAct00, mkLM]
          · simp [evalMat_r0 R .h1 rfl (succH1 R) rfl, succH1, evalMat_add, evalMat_single, graphAct00, mkLM]
        · dsimp only; rw [evalMat_r0 R .h1 rfl (succH1 R) rfl]; unfold succH1; simp [evalMat_add, evalMat_single, graphAct00]
        · dsimp only; rw [evalMat_r0 R .h1 rfl (succH1 R) rfl]; unfold succH1; simp [evalMat_add, evalMat_single, graphAct00]
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rcases n with _ | _ | m <;> try exact Fin.elim0 j
        dsimp only; rw [evalMat_r0 R .h1 rfl (succH1 R) rfl]; unfold succH1
        simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
          Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
          row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1]
        rw [rawAt_elim0 R 0 rfl, graphRaw_act_succH1_r0q R m ((x 1).2)]
        have hj : j.1 < m + 1 := j.2
        dsimp only; rw [dif_pos (by omega)]
        exact congrArg ((x 1).2) (Fin.ext (by dsimp only; omega))
    | iota1 =>
      ext j
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rcases n with _ | _ | _ | m
        · fin_cases j <;> (
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
              Fin.isValue, ↓reduceDIte, r1Dim0_3, Nat.not_lt, Nat.reduceLT, Nat.reduceLeDiff,
              evalMat_r0 R .iota1 rfl (succIota1 R) rfl, succIota1, evalMat_add, evalMat_single,
              reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add, Prod.fst_zero, Pi.zero_apply,
              add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self, SuccIdx.r1a.injEq, SuccIdx.r1c.injEq,
              Fin.reduceEq, row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1,
              P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, aiota01, xR, aa, ac,
              (graphRaw R 0).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
              Int.reduceNeg, Int.reduceEq, map_zero, rawAt_projV]
            try simp [rawAt, graphAct00, mkLM, SuccIdx.base, r1Dim0_3])
        · dsimp only; split_ifs <;> (
            rw [evalMat_r0 R .iota1 rfl (succIota1 R) rfl]; unfold succIota1
            simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
              Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, graphAct00, LinearMap.zero_apply,
              row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
              rawAt_elim0 (n := 1) R 0 rfl, rawAt_elim1 (n := 1) R 0 rfl, rawAt_zero (n := 1) R 0,
              map_zero, ite_self, P1ZeroDiffRaw.projV_apply_self]; try rfl)
        · dsimp only
          rw [evalMat_r0 R .iota1 rfl (succIota1 R) rfl]; unfold succIota1
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, graphAct00, LinearMap.zero_apply,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
            rawAt_elim0 (n := 2) R 0 rfl, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, aiota01, xR, ac,
            (graphRaw R 2).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
            ↓reduceDIte, Int.reduceNeg, Int.reduceEq, map_zero, rawAt_projV]
          split_ifs <;> simp [rawAt]
        · dsimp only
          rw [evalMat_r0 R .iota1 rfl (succIota1 R) rfl]; unfold succIota1
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, graphAct00, LinearMap.zero_apply,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
            rawAt_elim0 (n := m + 3) R 0 rfl, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, aiota01, xR, ac,
            (graphRaw R (m + 3)).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
            ↓reduceDIte, Int.reduceNeg, Int.reduceEq, map_zero, rawAt_projV]
          split_ifs <;> simp [rawAt]
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rcases n with _ | _ | _ | m <;> try exact Fin.elim0 j
        dsimp only; rw [evalMat_r0 R .iota1 rfl (succIota1 R) rfl]; unfold succIota1
        simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
          Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
          row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1]
        rw [rawAt_elim0 R 0 rfl, graphRaw_act_iota1_r1q R (m + 1) ((x 1).2)]
        have hj : j.1 < m + 1 := j.2
        simp only [graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> first | omega | rfl | exact congrArg ((x 1).2) (Fin.ext (by dsimp only; omega))
    | iota01 =>
      ext j
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rcases n with _ | _ | m
        · dsimp only; split_ifs <;>
            (rw [evalMat_r0 R .iota01 rfl (succIota01 R) rfl]; unfold succIota01
             simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
               Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, graphAct00, LinearMap.zero_apply,
               row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
               rawAt_elim1 (n := 0) R 0 rfl, rawAt_zero (n := 0) R 0, map_zero,
               ite_self, P1ZeroDiffRaw.projV_apply_self]; try rfl)
        · dsimp only; rw [evalMat_r0 R .iota01 rfl (succIota01 R) rfl]; unfold succIota01
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, graphAct00, LinearMap.zero_apply,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
            rawAt_elim0 (n := 1) R 0 rfl, rawAt_elim1 (n := 1) R 0 rfl, rawAt_zero (n := 1) R 0,
            map_zero, ite_self, P1ZeroDiffRaw.projV_apply_self]; try rfl
        · dsimp only; rw [evalMat_r0 R .iota01 rfl (succIota01 R) rfl]; unfold succIota01
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
            rawAt_elim0 (n := m + 2) R 0 rfl, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, aiota01, xR, ac,
            (graphRaw R (m + 2)).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
            ↓reduceDIte, Int.reduceNeg, Int.reduceEq, map_zero, rawAt_projV]
          simp only [graphAct00, LinearMap.zero_apply, Pi.zero_apply]
          repeat (any_goals split_ifs)
          all_goals simp [rawAt]
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rcases n with _ | _ | m <;> try exact Fin.elim0 j
        dsimp only; rw [evalMat_r0 R .iota01 rfl (succIota01 R) rfl]; unfold succIota01
        simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
          Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
          row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1]
        rw [rawAt_elim0 R 0 rfl, graphRaw_act_iota01_r0q R m (fun k ↦ (x 0).2 k.castSucc)]
        have hj : j.1 < m + 1 := j.2
        simp only [graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> first | omega | rfl | exact congrArg ((x 0).2) (Fin.ext (by dsimp only [Fin.val_castSucc, Fin.val_mk]; omega))
    | iota00 =>
      ext j
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rcases n with _ | _ | m
        · dsimp only; split_ifs <;>
            (rw [evalMat_r0 R .iota00 rfl (succIota00 R) rfl]; unfold succIota00
             simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
               Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, graphAct00, LinearMap.zero_apply,
               row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
               rawAt_elim1 (n := 0) R 0 rfl, rawAt_zero (n := 0) R 0, map_zero,
               ite_self, P1ZeroDiffRaw.projV_apply_self]; try rfl)
        · dsimp only; rw [evalMat_r0 R .iota00 rfl (succIota00 R) rfl]; unfold succIota00
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, graphAct00, LinearMap.zero_apply,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
            rawAt_elim0 (n := 1) R 0 rfl, rawAt_elim1 (n := 1) R 0 rfl, rawAt_zero (n := 1) R 0,
            map_zero, ite_self, P1ZeroDiffRaw.projV_apply_self]; try rfl
        · dsimp only; rw [evalMat_r0 R .iota00 rfl (succIota00 R) rfl]; unfold succIota00
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
            rawAt_elim0 (n := m + 2) R 0 rfl, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, aiota00, xR, ac,
            (graphRaw R (m + 2)).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
            ↓reduceDIte, Int.reduceNeg, Int.reduceEq, map_zero, rawAt_projV]
          simp only [graphAct00, LinearMap.zero_apply, Pi.zero_apply]
          repeat (any_goals split_ifs)
          all_goals simp [rawAt]
      · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun]
        rcases n with _ | _ | m <;> try exact Fin.elim0 j
        dsimp only; rw [evalMat_r0 R .iota00 rfl (succIota00 R) rfl]; unfold succIota00
        simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
          Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
          row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, rawAt_zero, map_zero]
        rw [rawAt_elim0 R 0 rfl, rawAt_elim0 R 0 rfl]
        have hsum := congrFun (graphRaw_act_iota00_r0q R m ((x 0).2)) ⟨m + 2 - j.1, by simp [graphDim0]; omega⟩
        simp only [Pi.add_apply] at hsum
        rw [hsum]
        have hj : j.1 < m + 1 := j.2
        simp only [graphAct11, mkLM, LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> first | omega | rfl | exact congrArg ((x 0).2) (Fin.ext (by dsimp only; omega))
    | _ => simp [P1Label.deg] at hd
  · rw [gmAct_pA, (graphRaw R (n + 1)).labelEnd_apply_ne hv]
    have hr0 : ∀ i : SuccIdx, i.vert ≠ l.src →
        r0 (srAct R (pA (withPin := false) R l hl) (sInc R n x)) i = 0 := fun i hi ↦ by
      rw [show srAct R (pA R l hl) (sInc R n x) = srAct R (eP1 R l.src) (srAct R (pA R l hl) (sInc R n x)) from
        (succRow_smul_pA_cut R l hl _).symm, succRow_r0_idem, if_neg hi]
    have hr1 : ∀ i : SuccIdx, i.vert ≠ l.src →
        r1 (srAct R (pA (withPin := false) R l hl) (sInc R n x)) i = 0 := fun i hi ↦ by
      rw [show srAct R (pA R l hl) (sInc R n x) = srAct R (eP1 R l.src) (srAct R (pA R l hl) (sInc R n x)) from
        (succRow_smul_pA_cut R l hl _).symm, succRow_r1_idem, if_neg hi]
    fin_cases v <;> ext j <;> dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun] <;>
      try first | exact Fin.elim0 j | rfl
    · rcases n with _ | _ | m
      · exact Fin.elim0 j
      · simp [hr0 .p0r hv]
      · dsimp only; split_ifs <;> simp [hr1 .p0x hv, hr1 .p0y hv]
    · rcases n with _ | _ <;> first | exact Fin.elim0 j | simp [hr0 .p1 hv]
    · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | simp [hr1 .p1 hv]
    · rcases n with _ | _ | _ <;> dsimp only <;> (try split_ifs) <;> simp [hr0 (.r0a 0) hv, hr0 (.r0c _) hv]
    · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | simp [hr0 .r0q hv]
    · rcases n with _ | _ | _ | _ <;> dsimp only <;> (try split_ifs) <;> simp [hr0 (.r1a _) hv, hr0 (.r1c _) hv]
    · rcases n with _ | _ | _ | _ <;> first | exact Fin.elim0 j | simp [hr0 .r1q hv]
    · simp [hr0 .e hv]
    · simp [hr0 .h hv]
    · simp [hr0 .q0 hv]
    · simp [hr0 .q1x hv, hr0 .q1y hv]

/-! ### Section 5d: Explicit diagonal-resolution lift for `withPin = false` -/

section DiagFalse

local instance (priority := high) : Quiver (Fin 8) := p1DiagQuiver false
local instance (priority := high) (i j : Fin 8) : DecidableEq (i ⟶ j) := Classical.decEq _

private abbrev p1F (R : Type) [CommRing R] := p1QD R false

private lemma srAct_neg_right {n : ℕ} (a : (p1Alg R false).A) (y : (succRow R false n).M) :
    srAct R a (-y) = -srAct R a y := by
  letI : Module (p1Alg R false).Aᵐᵒᵖ (succRow R false n).M := (succRow R false n).rmodule
  exact smul_neg (op a) y

private lemma srAct_zero_left {n : ℕ} (y : (succRow R false n).M) :
    srAct R 0 y = 0 := by
  letI : Module (p1Alg R false).Aᵐᵒᵖ (succRow R false n).M := (succRow R false n).rmodule
  change op (0 : (p1Alg R false).A) • y = 0
  rw [op_zero, zero_smul]

private lemma sInc_idem' (n : ℕ) (v : Fin 8) (x : (graphMod R false (n + 1)).M) :
    sInc R n (gmAct R (eP1 (withPin := false) R v) x) =
      srAct R (eP1 (withPin := false) R v) (sInc R n x) := sInc_idem R n v x

private lemma sHom_idem' (n : ℕ) (v : Fin 8) (y : (succRow R false n).M) :
    sHom R n (srAct R (eP1 (withPin := false) R v) y) =
      srAct R (eP1 (withPin := false) R v) (sHom R n y) := by
  refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [r0_sHom, succRow_r0_idem, r0_sHom]
    cases i with
    | p0x | p0y =>
      rcases n with _ | _
      · funext j; simp only [sHom0, succRow_r0_idem, SuccIdx.vert]; split_ifs <;> simp
      · funext j; exact Fin.elim0 j
    | r0a k | r0b k =>
      rcases n with _ | _ | _ <;> (funext j; simp only [sHom0, succRow_r0_idem, SuccIdx.vert]; split_ifs <;> simp)
    | r1a k | r1b k =>
      rcases n with _ | _ | _ | _ <;> (funext j; simp only [sHom0, succRow_r0_idem, SuccIdx.vert]; split_ifs <;> simp)
    | q1r => funext j; simp only [sHom0, succRow_r0_idem, SuccIdx.vert]; split_ifs <;> simp
    | _ => simp [sHom0]
  · rw [r1_sHom, succRow_r1_idem, r1_sHom]
    cases i with
    | p0y =>
      rcases n with _ | _ | _
      · funext j; exact Fin.elim0 j
      · funext j; exact Fin.elim0 j
      · funext j; simp only [sHom1, succRow_r1_idem, SuccIdx.vert]; split_ifs <;> simp <;> try omega
    | _ => simp [sHom1]

private lemma srAct_pA_cut {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (y : (succRow R false n).M) :
    srAct R (eP1 (withPin := false) R l.src) (srAct R (pA (withPin := false) R l hl) y) =
      srAct R (pA (withPin := false) R l hl) y := succRow_smul_pA_cut R l hl y

private lemma srAct_pA_cutIn {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (y : (succRow R false n).M) :
    srAct R (pA (withPin := false) R l hl) (srAct R (eP1 (withPin := false) R l.tgt) y) =
      srAct R (pA (withPin := false) R l hl) y := succRow_smul_pA_cutIn R l hl y

private def srActLM {n : ℕ} (a : (p1Alg R false).A) :
    (succRow R false n).M →ₗ[R] (succRow R false n).M where
  toFun := srAct R a
  map_add' := srAct_add_right R a
  map_smul' c y := (srAct_smul_right R c a y).trans rfl

private lemma graphMod_d_eq_zero (withPin : Bool) (n : ℕ) : (graphMod R withPin n).d = 0 := rfl

private lemma graphMod_grading_zero_iff {withPin : Bool} {n : ℕ} {x : (graphMod R withPin n).M} :
    x ∈ (graphMod R withPin n).grading 0 ↔ ∀ v : Fin 8, (x v).2 = 0 := Iff.rfl

private lemma graphMod_grading_one_iff {withPin : Bool} {n : ℕ} {x : (graphMod R withPin n).M} :
    x ∈ (graphMod R withPin n).grading 1 ↔ ∀ v : Fin 8, (x v).1 = 0 := Iff.rfl

private lemma graphMod_eq_zero_of_ne {withPin : Bool} {n : ℕ} {m : ℤ}
    (h0 : m ≠ 0) (h1 : m ≠ 1) {x : (graphMod R withPin n).M}
    (hx : x ∈ (graphMod R withPin n).grading m) : x = 0 := by
  change x ∈ (graphRaw R n).degSub m at hx
  rwa [(graphRaw R n).degSub_eq_bot h0 h1, Submodule.mem_bot] at hx

private lemma gmAct_idem {n : ℕ} (v : Fin 8) (x : (graphMod R false n).M) (w : Fin 8) :
    gmAct R (eP1 (withPin := false) R v) x w = if w = v then x w else 0 := by
  change ((graphRaw R n).action false (vertexIdempotent R v)).unop x w = _
  rw [(graphRaw R n).action_vertexIdempotent false v]
  by_cases h : w = v
  · subst h; simp [P1ZeroDiffRaw.projV, P1V.toFin]
  · simp [P1ZeroDiffRaw.projV, P1V.toFin, h]

private lemma sPt0_r0q_d_zero {n : ℕ} (k : Fin 3) (v : Fin (graphDim0 n 4) → R) :
    (succRow R false n).d (sPt0 R (.r0c k) v) = 0 := by
  rw [succRow_d_eq]
  refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [r0_mkRow, r0_zero]
    cases i with
    | p0r => rcases n with _ | _ <;> (funext j; simp [sD0, r0_sPt0])
    | r0q => funext j; simp [sD0, r0_sPt0]
    | r1q => funext j; simp [sD0, r0_sPt0]
    | q1x | q1y => simp [sD0, r0_sPt0]
    | _ => rfl
  · rw [r1_mkRow, r1_zero]
    cases i with
    | p0r => rcases n with _ | _ | m <;> (funext j; simp [sD1, r1_sPt0])
    | _ => rfl

/-- Extra homotopy term for `fA0` at `n = 1, l = .iota00` (lives at `.r0c 0`, degree 0). -/
private def iota00Extra (n : ℕ) : (graphMod R false (n + 1)).M →ₗ[R] (succRow R false n).M :=
  match n with
  | 1 =>
    { toFun := fun x ↦ sPt0 (n := 1) R (.r0c 0) (fun _ ↦ -(x 0).2 0)
      map_add' := fun a b ↦ by
        refine row_ext R (fun i ↦ ?_) (fun i ↦ by simp [r1_add, r1_sPt0])
        simp only [r0_add, r0_sPt0, gm_add, Prod.snd_add, Pi.add_apply]
        split_ifs with h
        · subst h; funext j; simp only [Pi.add_apply]; ring
        · simp
      map_smul' := fun c a ↦ by
        refine row_ext R (fun i ↦ ?_) (fun i ↦ by simp [r1_smul, r1_sPt0])
        rw [r0_smul, r0_sPt0, r0_sPt0]
        split_ifs with h
        · subst h; funext j; change -(c * (a 0).2 0) = c * -(a 0).2 0; ring
        · simp }
  | _ => 0

private lemma iota00Extra_mem (n : ℕ) (m : ℤ) (x : (graphMod R false (n + 1)).M)
    (hx : x ∈ (graphMod R false (n + 1)).grading m) :
    iota00Extra R n x ∈ (succRow R false n).grading (m + (0 + (0 - 1))) := by
  by_cases hn : n = 1
  · subst hn; by_cases hm : m = 1
    · subst hm; exact sPt0_mem R (.r0c 0) _ (by decide)
    · have hz : (x 0).2 = 0 := by
        by_cases h0 : m = 0
        · subst h0; exact hx 0
        · rw [graphMod_eq_zero_of_ne R h0 hm hx]; rfl
      have : iota00Extra R 1 x = 0 := by
        change sPt0 (n := 1) R (.r0c 0) (fun _ ↦ -(x 0).2 0) = 0
        rw [hz, Pi.zero_apply, neg_zero]
        exact row_ext R (fun i ↦ by rw [r0_sPt0, r0_zero]; split_ifs with h <;> first | (subst h; rfl) | rfl)
          (fun i ↦ by rw [r1_sPt0, r1_zero])
      rw [this]; exact Submodule.zero_mem _
  · rcases n with _ | _ | _
    · exact Submodule.zero_mem _
    · exact (hn rfl).elim
    · exact Submodule.zero_mem _

/-- Initial arrow map for `withPin = false`: `-sHom (pA l • sInc x)` on degree-0 arrows, plus
`iota00Extra` on `l = .iota00`. -/
private def fA0 (n : ℕ) :
    (Σ i j : Fin 8, @Quiver.Hom (Fin 8) (p1DiagQuiver false) i j) →
      (graphMod R false (n + 1)).M →ₗ[R] (succRow R false n).M
  | ⟨_, _, ⟨l, hl, _, _⟩⟩ =>
    let hl' : l.isPin = false := hl.resolve_left (by decide)
    if l.deg = 0 then
      (-(sHom R n).comp ((srActLM R (pA (withPin := false) R l hl')).comp (sInc R n))) +
        (if l = .iota00 then iota00Extra R n else 0)
    else 0

private lemma fA0_hasDeg (n : ℕ) (b : Σ i j : Fin 8, @Quiver.Hom (Fin 8) (p1DiagQuiver false) i j) :
    (p1F R).HasDeg ((p1F R).diagonalBimoduleOfRight (graphMod R false (n + 1))) (succRow R false n)
      ((p1F R).degree b.2.2 + (0 - 1)) (fA0 R n b) := by
  rcases b with ⟨i, j, ⟨l, hl, hs, ht⟩⟩
  intro m x hx
  change fA0 R n ⟨i, j, ⟨l, hl, hs, ht⟩⟩ x ∈ (succRow R false n).grading (m + (l.deg + (0 - 1)))
  dsimp only [fA0]
  split_ifs with hd hi
  · refine Submodule.add_mem _ (Submodule.neg_mem _ ?_) ?_
    · have hs1 := sInc_mem R n m x hx
      have hs2 : srAct R (pA (withPin := false) R l (hl.resolve_left (by decide))) (sInc R n x) ∈
          (succRow R false n).grading (m + 0) :=
        by simpa only [hd] using succRow_smul_pA_mem R l (hl.resolve_left (by decide)) hs1
      have hs3 := sHom_mem R n (m + 0) _ hs2
      rwa [show m + 0 - 1 = m + (l.deg + (0 - 1)) by omega] at hs3
    · rw [hd]; exact iota00Extra_mem R n m x hx
  · rw [LinearMap.add_apply, LinearMap.zero_apply, add_zero]
    refine Submodule.neg_mem _ ?_
    have hs1 := sInc_mem R n m x hx
    have hs2 : srAct R (pA (withPin := false) R l (hl.resolve_left (by decide))) (sInc R n x) ∈
        (succRow R false n).grading (m + 0) :=
      by simpa only [hd] using succRow_smul_pA_mem R l (hl.resolve_left (by decide)) hs1
    have hs3 := sHom_mem R n (m + 0) _ hs2
    rwa [show m + 0 - 1 = m + (l.deg + (0 - 1)) by omega] at hs3
  · exact Submodule.zero_mem _

/-- Initial degree-0 diagonal-resolution map `F0 : DiagHom (p1F R) L_{n+1} (succRow R false n) 0`. -/
private def F0 (n : ℕ) :
    DiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) 0 :=
  mkDiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) 0
    (sInc R n) (fA0 R n)
    (fun m x hx ↦ by
      have h := sInc_mem R n m x hx; rw [add_zero]
      exact fun i ↦ h i)
    (fA0_hasDeg R n)

private lemma vVal_F0 (n : ℕ) (x : (graphMod R false (n + 1)).M) :
    vVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) x = sInc R n x :=
  vVal_mkDiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) 0 _ _ _ _
    (fun i y ↦ sInc_idem R n i y) x

private lemma aVal_F0_pA (n : ℕ) (l : P1Label) (hl : l.isPin = false)
    (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
        (pA (withPin := false) R l hl) x =
      if l.deg = 0 then
        -(sHom R n (srAct R (pA (withPin := false) R l hl) (sInc R n x))) +
          if l = .iota00 then iota00Extra R n x else 0
      else 0 := by
  let : Module (p1Alg R false).Aᵐᵒᵖ (graphMod R false (n + 1)).M := (graphMod R false (n + 1)).rmodule
  let : Module (p1Alg R false).Aᵐᵒᵖ (succRow R false n).M := (succRow R false n).rmodule
  conv_lhs => rw [F0, pA, aVal_mkDiagHom]
  dsimp only [fA0, mkA, P1V.of]
  change op (vertexIdempotent R l.src) •
      ((if l.deg = 0 then
          (-(sHom R n).comp ((srActLM R (pA (withPin := false) R l hl)).comp (sInc R n))) +
            (if l = .iota00 then iota00Extra R n else 0)
        else 0) (gmAct R (eP1 (withPin := false) R l.tgt) x)) = _
  split_ifs with hd hi
  · rw [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      show srActLM R (pA R l hl) _ = srAct R (pA R l hl) _ from rfl,
      show op (vertexIdempotent R l.src) • _ =
        srAct R (eP1 (withPin := false) R l.src) _ from rfl,
      srAct_add_right, srAct_neg_right, sInc_idem', srAct_pA_cutIn,
      ← sHom_idem', srAct_pA_cut]
    congr 1; subst hi
    rcases n with _ | _ | _
    · exact srAct_zero_right R _
    · change srAct R (eP1 R 2) (sPt0 (n := 1) R (.r0c 0) (fun _ ↦ -(gmAct R (eP1 R 0) x 0).2 0)) =
        sPt0 (n := 1) R (.r0c 0) (fun _ ↦ -(x 0).2 0)
      rw [show (gmAct R (eP1 R 0) x 0).2 = (x 0).2 from by
        change ((gmAct R (eP1 R 0) x) 0).2 = _; rw [gmAct_idem]; simp]
      exact row_ext R (fun i ↦ by
        by_cases hi : i = .r0c 0
        · subst hi; rw [succRow_r0_idem, ite_eq_left rfl, r0_sPt0, dite_eq_left rfl]
        · rw [succRow_r0_idem, r0_sPt0, dite_eq_right hi, ite_self])
        (fun i ↦ by rw [succRow_r1_idem, r1_sPt0, ite_self])
    · exact srAct_zero_right R _
  · rw [LinearMap.add_apply, LinearMap.zero_apply, add_zero, LinearMap.neg_apply,
      LinearMap.comp_apply, LinearMap.comp_apply,
      show srActLM R (pA R l hl) _ = srAct R (pA R l hl) _ from rfl,
      show op (vertexIdempotent R l.src) • _ =
        srAct R (eP1 (withPin := false) R l.src) _ from rfl,
      srAct_neg_right, sInc_idem', srAct_pA_cutIn, ← sHom_idem', srAct_pA_cut, add_zero]
  · rw [LinearMap.zero_apply]; exact srAct_zero_right R _

private def g0 (n : ℕ) : DiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) (0 + 1) :=
  homogeneousMapDifferential (p1F R).algebra (F0 R n)

private lemma aVal_dF0_pA {n : ℕ} {m : ℤ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading m) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
        (pA (withPin := false) R l hl) x =
      (succRow R false n).d (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n)
        (F0 R n) (pA R l hl) x) +
      (srAct R (pA R l hl) (sInc R n x) - sInc R n (gmAct R (pA R l hl) x) +
        m.negOnePow • aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n)
          (F0 R n) (p1LabelBoundary R l) x) := by
  have h := aVal_d' (p1F R) (graphMod R false (n + 1)) (succRow R false n) rfl (F0 R n)
    (pA (withPin := false) R l hl) hx
  rw [vVal_F0, vVal_F0, show DifferentialGraded.gradedSign R 0 = 1 by simp [DifferentialGraded.gradedSign], one_smul] at h
  exact h.trans (by
    congr 3
    rw [show (p1F R).algebra.d (pA R l hl) = p1LabelBoundary R l from p1Alg_d_pA R l hl])

/-- On every degree-0 non-pin arrow `l`, `aVal (δ F0) (pA l) = 0`. -/
private lemma aVal_g0_deg0 {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = 0)
    (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
      (pA (withPin := false) R l hl) x = 0 := by
  induction x using DirectSum.Decomposition.inductionOn (graphMod R false (n + 1)).grading with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | @homogeneous m x =>
    rw [aVal_dF0_pA R l hl x.2, aVal_F0_pA, ite_eq_left hd]
    have hb : p1LabelBoundary (withPin := false) R l = 0 := by
      cases l <;> first | rfl | simp [P1Label.deg] at hd
    rw [hb, aVal_zero, smul_zero, add_zero]
    have hex : (succRow R false n).d (if l = .iota00 then iota00Extra R n x.1 else 0) = 0 := by
      split_ifs with hi
      · rcases n with _ | _ | _
        · exact map_zero _
        · exact sPt0_r0q_d_zero R 0 _
        · exact map_zero _
      · exact map_zero _
    rw [map_add, map_neg, hex, add_zero, ← sProj_srAct_sInc_deg0 R l hl hd x.1]
    set y := srAct R (pA (withPin := false) R l hl) (sInc R n x.1)
    have hdy : (succRow R false n).d y = 0 := by
      have hd' : pA (withPin := false) R l hl ∈ (p1Alg R false).grading 0 := by
        have h := (HasSpec.ofLabel (withPin := false) R l hl).deg; rwa [hd] at h
      have hleb := (succRow R false n).leibniz m 0 (sInc R n x.1) (pA R l hl)
        (sInc_mem R n m x.1 x.2) hd'
      change (succRow R false n).d y = srAct R (pA R l hl) ((succRow R false n).d (sInc R n x.1)) +
        (m.negOnePow : ℤ) • srAct R ((p1Alg R false).d (pA R l hl)) (sInc R n x.1) at hleb
      rw [hleb, sD_sInc, srAct_zero_right, zero_add, p1Alg_d_pA, hb, srAct_zero_left, smul_zero]
    have hsdr := sInc_sProj_add_htpy R n y
    rw [hdy, map_zero, add_zero] at hsdr
    calc -(succRow R false n).d (sHom R n y) + (y - sInc R n (sProj R n y))
        = y - (sInc R n (sProj R n y) + (succRow R false n).d (sHom R n y)) := by abel
      _ = y - y := by rw [hsdr]
      _ = 0 := sub_self y

set_option maxHeartbeats 800000 in
/-- Explicit values of `sHom (srAct (pA l) (sInc x))` for degree-0 non-pin `l` and `x ∈ X^1`. -/
private lemma sHom_srAct_sInc_deg1 {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = 0)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    sHom R n (srAct R (pA (withPin := false) R l hl) (sInc R n x)) =
      match n, l with
      | m + 2, .kron 1 true => sPt0 (n := m + 2) R (.r1b 2) (fun _ ↦ -(x 2).2 ⟨m, by simp [graphDim1]⟩)
      | m + 2, .kron 1 false => sPt0 (n := m + 2) R (.r1a 0) (fun _ ↦ (x 2).2 ⟨0, by simp [graphDim1]⟩)
      | _, _ => 0 := by
  have hy1 : srAct R (pA (withPin := false) R l hl) (sInc R n x) ∈ (succRow R false n).grading 1 := by
    simpa [hd] using succRow_smul_pA_mem R l hl (sInc_mem R n 1 x hx)
  have hsh0 : sHom R n (srAct R (pA (withPin := false) R l hl) (sInc R n x)) ∈
      (succRow R false n).grading 0 := by
    simpa using sHom_mem R n 1 _ hy1
  have hr1z : ∀ i, r1 (sHom R n (srAct R (pA R l hl) (sInc R n x))) i = 0 := fun i ↦ by
    cases i with
    | q1r => funext j; exact Fin.elim0 j
    | _ => exact ((mem_succRow_grading_iff R).mp hsh0 _).2 (by simp [SuccIdx.deg])
  have hcut : ∀ i : SuccIdx, i.vert ≠ l.src →
      r0 (sHom R n (srAct R (pA R l hl) (sInc R n x))) i = 0 := fun i hi ↦ by
    rw [show sHom R n (srAct R (pA R l hl) (sInc R n x)) =
        srAct R (eP1 R l.src) (sHom R n (srAct R (pA R l hl) (sInc R n x))) from by
      rw [← sHom_idem', srAct_pA_cut], succRow_r0_idem, ite_eq_right hi]
  cases n with
  | zero =>
    have hx0 : x = 0 := funext fun v ↦ Prod.ext (hx v) (funext fun j ↦ by fin_cases v <;> exact Fin.elim0 j)
    subst hx0; simp [map_zero, srAct_zero_right]
  | succ n' =>
    have hzero_non23 : l.src ≠ 2 → l.src ≠ 3 →
        sHom R (n' + 1) (srAct R (pA R l hl) (sInc R (n' + 1) x)) = 0 := fun h2 h3 ↦ by
      refine row_ext R (fun i ↦ ?_) (fun i ↦ by rw [hr1z, r1_zero])
      rw [r0_zero]; by_cases hv : i.vert = l.src
      · rw [r0_sHom]; cases i with
        | p0x | p0y => funext j; exact Fin.elim0 j
        | r0a _ | r0b _ => exact (h2 (by simpa [SuccIdx.vert] using hv.symm)).elim
        | r1a _ | r1b _ => exact (h3 (by simpa [SuccIdx.vert] using hv.symm)).elim
        | q1r =>
          have : r0 (srAct R (pA R l hl) (sInc R (n' + 1) x)) .q1y = 0 :=
            ((mem_succRow_grading_iff R).mp hy1 .q1y).1 (by decide)
          funext j; simp [sHom0, this]
        | _ => rfl
      · exact hcut i hv
    cases l with
    | kron b isX =>
      fin_cases b
      · dsimp only [Fin.isValue, Fin.zero_eta] at *
        cases n' <;> exact hzero_non23 (by simp [P1Label.src]) (by simp [P1Label.src])
      · dsimp only [Fin.isValue, Fin.mk_one] at *
        cases n' with
        | zero =>
          have hinc2 : srAct R (eP1 (withPin := false) R 2) (sInc R 1 x) = 0 := by
            rw [← sInc_idem']
            have : gmAct R (eP1 R 2) x = 0 := funext fun v ↦ by
              rw [gmAct_idem]; split_ifs with hv
              · subst hv; exact Prod.ext (hx 2) (funext fun j ↦ Fin.elim0 j)
              · rfl
            rw [this, map_zero]
          have : srAct R (pA R (.kron 1 isX) hl) (sInc R 1 x) = 0 := by
            rw [← srAct_pA_cutIn R (.kron 1 isX) hl, P1Label.tgt, hinc2, srAct_zero_right]
          cases isX <;> simp [this]
        | succ m =>
          cases isX with
          | true =>
            have hr1q : r0 (srAct R (xR R) (sInc R (m + 2) x)) .r1q = fun j ↦
                if h : 2 ≤ j.1 ∧ j.1 ≤ m + 2 then (x 2).2 ⟨m + 2 - j.1, by simp [graphDim1]; omega⟩ else 0 := by
              rw [evalMat_r0 R (.kron 1 true) rfl (succXR R) rfl]; unfold succXR
              simp only [evalMat_add, evalMat_sum, evalMat_single, Fin.sum_univ_two, Fin.sum_univ_three,
                reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add, Pi.zero_apply, Prod.fst_zero,
                zero_add, add_zero, map_neg, MulOpposite.unop_neg, P1ZeroDiffRaw.action_mul, aq0R, aVR,
                graphRaw_act_qR_zero, graphRaw_act_vzR_zero, LinearMap.zero_comp, LinearMap.zero_apply,
                map_zero, neg_zero]
              rw [row_ent_eq_rawAt, r0_sInc, r1_sInc, xQ, (graphRaw R (m + 2)).action_pA false,
                rawAt_labelEnd_deg0 R (.kron 2 true) rfl, rawAt_projV]
              funext j; simp only [rawAt, ↓reduceDIte, sInc0, graphAct00, polyMulX, LinearMap.coe_mk, AddHom.coe_mk]
              repeat split_ifs <;> first | omega | rfl
            change _ = sPt0 (n := m + 2) R (.r1b 2) (fun _ ↦ -(x 2).2 ⟨m, by simp [graphDim1]⟩)
            refine row_ext R (fun i ↦ ?_) (fun i ↦ by rw [hr1z, r1_sPt0])
            rw [r0_sPt0]
            by_cases hv : i.vert = 3
            · rw [r0_sHom]; cases i with
              | r1a k =>
                rcases m with _ | m'
                · funext j; simp [sHom0, hr1q]
                · funext j; simp [sHom0, hr1q]; omega
              | r1b k => fin_cases k <;> funext j <;> simp [sHom0, hr1q]
              | _ => simp [SuccIdx.vert, sHom0] at hv ⊢
            · exact (hcut i hv).trans (by
                split_ifs with hi
                · subst hi; simp [SuccIdx.vert] at hv
                · rfl)
          | false =>
            have hr1q : r0 (srAct R (yR R) (sInc R (m + 2) x)) .r1q = fun j ↦
                if h : 3 ≤ j.1 ∧ j.1 ≤ m + 3 then (x 2).2 ⟨m + 3 - j.1, by simp [graphDim1]; omega⟩ else 0 := by
              rw [evalMat_r0 R (.kron 1 false) rfl (succYR R) rfl]; unfold succYR
              simp only [evalMat_add, evalMat_sum, evalMat_single, Fin.sum_univ_two, Fin.sum_univ_three,
                reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add, Pi.zero_apply, Prod.fst_zero,
                zero_add, add_zero, map_neg, MulOpposite.unop_neg, P1ZeroDiffRaw.action_mul, aq1R,
                graphRaw_act_qR_zero, LinearMap.zero_comp, LinearMap.zero_apply, map_zero, neg_zero]
              rw [row_ent_eq_rawAt, r0_sInc, r1_sInc, yQ, (graphRaw R (m + 2)).action_pA false,
                rawAt_labelEnd_deg0 R (.kron 2 false) rfl, rawAt_projV]
              funext j; simp only [rawAt, ↓reduceDIte, sInc0, graphAct00, polyMulY, LinearMap.coe_mk, AddHom.coe_mk]
              repeat split_ifs
              all_goals simp only [Fin.lt_def, Fin.val_zero] at *
              all_goals first | omega | rfl | exact congrArg ((x 2).2) (Fin.ext (by simp only [Fin.val_mk]; omega))
            change _ = sPt0 (n := m + 2) R (.r1a 0) (fun _ ↦ (x 2).2 ⟨0, by simp [graphDim1]⟩)
            refine row_ext R (fun i ↦ ?_) (fun i ↦ by rw [hr1z, r1_sPt0])
            rw [r0_sPt0]
            by_cases hv : i.vert = 3
            · rw [r0_sHom]; cases i with
              | r1a k => fin_cases k <;> (rcases m with _ | m' <;> funext j <;> simp [sHom0, hr1q] <;> try omega)
              | r1b k => fin_cases k <;> funext j <;> simp [sHom0, hr1q]
              | _ => simp [SuccIdx.vert, sHom0] at hv ⊢
            · exact (hcut i hv).trans (by
                split_ifs with hi
                · subst hi; simp [SuccIdx.vert] at hv
                · rfl)
      · dsimp only [Fin.isValue, Fin.reduceFinMk] at *
        cases n' <;> exact hzero_non23 (by simp [P1Label.src]) (by simp [P1Label.src])
    | h1 =>
      cases n' with
      | zero =>
        have hinc1 : srAct R (eP1 (withPin := false) R 1) (sInc R 1 x) = 0 := by
          rw [← sInc_idem']
          have : gmAct R (eP1 R 1) x = 0 := funext fun v ↦ by
            rw [gmAct_idem]; split_ifs with hv
            · subst hv; exact Prod.ext (hx 1) (funext fun j ↦ Fin.elim0 j)
            · rfl
          rw [this, map_zero]
        have : srAct R (pA R .h1 hl) (sInc R 1 x) = 0 := by
          rw [← srAct_pA_cutIn R .h1 hl, P1Label.tgt, hinc1, srAct_zero_right]
        simp [this]
      | succ m =>
        have hr0q : r0 (srAct R (ah1 R) (sInc R (m + 2) x)) .r0q = fun j ↦
            if h : 2 ≤ j.1 ∧ j.1 ≤ m + 2 then (x 1).2 ⟨m + 2 - j.1, by simp [graphDim1]; omega⟩ else 0 := by
          rw [evalMat_r0 R .h1 rfl (succH1 R) rfl]; unfold succH1
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1]
          rw [rawAt_elim0 (n := m + 2) R 0 rfl, graphRaw_act_succH1_r0q R m ((x 1).2)]
        refine row_ext R (fun i ↦ ?_) (fun i ↦ by rw [hr1z, r1_zero])
        rw [r0_zero]; by_cases hv : i.vert = 2
        · rw [r0_sHom]; cases i with
          | r0a k => funext j; simp [sHom0, hr0q]; omega
          | r0b k => fin_cases k <;> funext j <;> simp [sHom0, hr0q]
          | r0c _ | r0q => rfl
          | _ => simp [SuccIdx.vert] at hv
        · exact hcut i hv
    | iota1 =>
      cases n' with
      | zero =>
        have hinc1 : srAct R (eP1 (withPin := false) R 1) (sInc R 1 x) = 0 := by
          rw [← sInc_idem']
          have : gmAct R (eP1 R 1) x = 0 := funext fun v ↦ by
            rw [gmAct_idem]; split_ifs with hv
            · subst hv; exact Prod.ext (hx 1) (funext fun j ↦ Fin.elim0 j)
            · rfl
          rw [this, map_zero]
        have : srAct R (pA R .iota1 hl) (sInc R 1 x) = 0 := by
          rw [← srAct_pA_cutIn R .iota1 hl, P1Label.tgt, hinc1, srAct_zero_right]
        simp [this]
      | succ m =>
        have hr1q : ∀ j : Fin (graphDim0 (m + 2) 7),
            r0 (srAct R (aiota1 R) (sInc R (m + 2) x)) .r1q j ≠ 0 → 3 ≤ j.1 ∧ j.1 ≤ m + 2 := by
          rw [evalMat_r0 R .iota1 rfl (succIota1 R) rfl]; unfold succIota1
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1]
          rw [rawAt_elim0 (n := m + 2) R 0 rfl, graphRaw_act_iota1_r1q R m ((x 1).2)]
          rcases m with _ | m'
          · intro j hj; exact (hj rfl).elim
          · intro j hj; dsimp only at hj; split_ifs at hj with h
            · omega
            · exact (hj rfl).elim
        refine row_ext R (fun i ↦ ?_) (fun i ↦ by rw [hr1z, r1_zero])
        rw [r0_zero]; by_cases hv : i.vert = 3
        · rw [r0_sHom]; cases i with
          | r1a k =>
            rcases m with _ | m' <;> funext j <;> simp only [sHom0, Pi.zero_apply]
            · by_contra h; have := hr1q _ h; simp [graphDim0] at this; try omega
            · by_contra h; have := hr1q _ h; simp [graphDim0] at this; try omega
          | r1b k =>
            funext j; simp only [sHom0, Pi.zero_apply, neg_eq_zero]
            by_contra h; have := hr1q _ h; simp [graphDim0] at this; try omega
          | r1c _ | r1q => rfl
          | _ => simp [SuccIdx.vert] at hv
        · exact hcut i hv
    | iota01 =>
      cases n' with
      | zero =>
        refine row_ext R (fun i ↦ ?_) (fun i ↦ by rw [hr1z, r1_zero])
        have hr0q : r0 (srAct R (aiota01 R) (sInc R 1 x)) .r0q = 0 := by
          rw [evalMat_r0 R .iota01 rfl (succIota01 R) rfl]; unfold succIota01
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
            rawAt_elim0 (n := 1) R 0 rfl, rawAt_elim1 (n := 1) R 0 rfl, rawAt_zero (n := 1) R 0,
            map_zero]
        rw [r0_zero]; by_cases hv : i.vert = 2
        · rw [r0_sHom]; cases i with
          | r0a _ | r0b _ => funext j; simp [sHom0, hr0q]
          | r0c _ | r0q => rfl
          | _ => simp [SuccIdx.vert] at hv
        · exact hcut i hv
      | succ m =>
        have hr0q : r0 (srAct R (aiota01 R) (sInc R (m + 2) x)) .r0q = fun j ↦
            if h : 2 ≤ j.1 ∧ j.1 ≤ m + 2 ∧ (m + 2 - j.1) % 2 = 1 then
              (x 0).2 ⟨(m + 2 - j.1) / 2, by simp [graphDim1]; omega⟩ else 0 := by
          rw [evalMat_r0 R .iota01 rfl (succIota01 R) rfl]; unfold succIota01
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1]
          rw [rawAt_elim0 (n := m + 2) R 0 rfl,
            graphRaw_act_iota01_r0q R m (fun k ↦ (x 0).2 k.castSucc)]
          rfl
        refine row_ext R (fun i ↦ ?_) (fun i ↦ by rw [hr1z, r1_zero])
        rw [r0_zero]; by_cases hv : i.vert = 2
        · rw [r0_sHom]; cases i with
          | r0a k => funext j; simp [sHom0, hr0q]; omega
          | r0b k => fin_cases k <;> funext j <;> simp [sHom0, hr0q]
          | r0c _ | r0q => rfl
          | _ => simp [SuccIdx.vert] at hv
        · exact hcut i hv
    | iota00 =>
      cases n' with
      | zero =>
        refine row_ext R (fun i ↦ ?_) (fun i ↦ by rw [hr1z, r1_zero])
        have hr0q : r0 (srAct R (aiota00 R) (sInc R 1 x)) .r0q = 0 := by
          rw [evalMat_r0 R .iota00 rfl (succIota00 R) rfl]; unfold succIota00
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, SuccIdx.base,
            rawAt_elim0 (n := 1) R 0 rfl, rawAt_elim1 (n := 1) R 0 rfl, rawAt_elim1 (n := 1) R 1 rfl,
            rawAt_zero (n := 1) R 0, map_zero, map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
            P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, aiota1, ab, at_, aq1,
            (graphRaw R 1).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
            ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq]
          funext j; fin_cases j <;> simp [rawAt, rawAt_projV, graphAct00, mkLM]
        rw [r0_zero]; by_cases hv : i.vert = 2
        · rw [r0_sHom]; cases i with
          | r0a _ | r0b _ => funext j; simp [sHom0, hr0q]
          | r0c _ | r0q => rfl
          | _ => simp [SuccIdx.vert] at hv
        · exact hcut i hv
      | succ m =>
        have hr0q : r0 (srAct R (aiota00 R) (sInc R (m + 2) x)) .r0q = fun j ↦
            if h : 2 ≤ j.1 ∧ j.1 ≤ m + 2 ∧ (m + 2 - j.1) % 2 = 0 then
              (x 0).2 ⟨(m + 2 - j.1) / 2, by simp [graphDim1]; omega⟩ else 0 := by
          rw [evalMat_r0 R .iota00 rfl (succIota00 R) rfl]; unfold succIota00
          simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
            Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
            row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, rawAt_zero (n := m + 2) R 1, map_zero]
          rw [rawAt_elim0 (n := m + 2) R 0 rfl, rawAt_elim0 (n := m + 2) R 0 rfl]
          funext j
          have hsum := congrFun (graphRaw_act_iota00_r0q R m ((x 0).2)) j
          simpa only [Pi.add_apply] using hsum
        refine row_ext R (fun i ↦ ?_) (fun i ↦ by rw [hr1z, r1_zero])
        rw [r0_zero]; by_cases hv : i.vert = 2
        · rw [r0_sHom]; cases i with
          | r0a k => funext j; simp [sHom0, hr0q]; omega
          | r0b k => fin_cases k <;> funext j <;> simp [sHom0, hr0q]
          | r0c _ | r0q => rfl
          | _ => simp [SuccIdx.vert] at hv
        · exact hcut i hv
    | _ =>
      cases n' <;> exact hzero_non23 (by simp [P1Label.deg, P1Label.src] at hd ⊢)
        (by simp [P1Label.deg, P1Label.src] at hd ⊢)

private lemma aVal_F0_pA_deg1 {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
        (pA (withPin := false) R l hl) x =
      match n, l with
      | m + 2, .kron 1 true => sPt0 (n := m + 2) R (.r1b 2) (fun _ ↦ (x 2).2 ⟨m, by simp [graphDim1]⟩)
      | m + 2, .kron 1 false => sPt0 (n := m + 2) R (.r1a 0) (fun _ ↦ -(x 2).2 ⟨0, by simp [graphDim1]⟩)
      | 1, .iota00 => sPt0 (n := 1) R (.r0c 0) (fun _ ↦ -(x 0).2 0)
      | _, _ => 0 := by
  rw [aVal_F0_pA]
  by_cases hd : l.deg = 0
  · rw [ite_eq_left hd, sHom_srAct_sInc_deg1 R l hl hd hx]
    rcases n with _ | _ | m <;> cases l
    all_goals try (simp [iota00Extra, r0_zero]; done)
    all_goals
      rename_i b isX
      fin_cases b <;> cases isX
      all_goals
        refine row_ext R (fun i ↦ ?_) (fun i ↦ by simp [r1_neg, r1_add, r1_sPt0, r1_zero, iota00Extra])
        simp only [r0_add, r0_neg, r0_sPt0, r0_zero, add_zero, neg_zero, iota00Extra,
          LinearMap.zero_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          reduceCtorEq, ↓reduceIte]
        by_cases h1 : i = .r1b 2
        · subst h1; simp [r0_zero]; try (funext j; simp)
        · by_cases h2 : i = .r1a 0
          · subst h2; simp [r0_zero]; try (funext j; simp)
          · simp [h1, h2, r0_zero]
  · rw [ite_eq_right hd]
    rcases n with _ | _ | m <;> cases l <;> first | rfl | (simp [P1Label.deg] at hd)

private lemma aVal_F0_xR_deg1 {m : ℕ} {x : (graphMod R false (m + 3)).M}
    (hx : x ∈ (graphMod R false (m + 3)).grading 1) :
    aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (F0 R (m + 2))
      (xR (withPin := false) R) x = sPt0 (n := m + 2) R (.r1b 2) (fun _ ↦ (x 2).2 ⟨m, by simp [graphDim1]⟩) :=
  aVal_F0_pA_deg1 R (.kron 1 true) rfl hx

private lemma aVal_F0_yR_deg1 {m : ℕ} {x : (graphMod R false (m + 3)).M}
    (hx : x ∈ (graphMod R false (m + 3)).grading 1) :
    aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (F0 R (m + 2))
      (yR (withPin := false) R) x = sPt0 (n := m + 2) R (.r1a 0) (fun _ ↦ -(x 2).2 ⟨0, by simp [graphDim1]⟩) :=
  aVal_F0_pA_deg1 R (.kron 1 false) rfl hx

private lemma aVal_F0_iota00_1_deg1 {x : (graphMod R false 2).M}
    (hx : x ∈ (graphMod R false 2).grading 1) :
    aVal (p1F R) (graphMod R false 2) (succRow R false 1) (F0 R 1)
      (aiota00 (withPin := false) R) x = sPt0 (n := 1) R (.r0c 0) (fun _ ↦ -(x 0).2 0) :=
  aVal_F0_pA_deg1 R .iota00 rfl hx

private lemma aVal_F0_pA_zero_deg1 {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1)
    (h : match n, l with | _ + 2, .kron 1 _ => False | 1, .iota00 => False | _, _ => True) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
      (pA (withPin := false) R l hl) x = 0 := by
  rw [aVal_F0_pA_deg1 R l hl hx]
  rcases n with _ | _ | m <;> cases l <;> try first | rfl | exact h.elim
  all_goals rename_i b isX; fin_cases b <;> cases isX <;> first | rfl | exact h.elim

private lemma aVal_g0_pA_mem {n : ℕ} {m : ℤ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading m) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
      (pA (withPin := false) R l hl) x ∈ (succRow R false n).grading (m + l.deg) := by
  have h := aVal_ofArrow_hasDeg (p1F R) (graphMod R false (n + 1)) (succRow R false n)
    (g0 R n) ⟨l, Or.inr hl, rfl, rfl⟩ m x hx
  rwa [show (p1F R).degree ⟨l, Or.inr hl, rfl, rfl⟩ + (0 + 1 - 1) = l.deg by
    change l.deg + (0 + 1 - 1) = l.deg; omega] at h

private lemma aVal_g0_pA_neg1 {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = -1)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
        (pA (withPin := false) R l hl) x =
      srAct R (pA R l hl) (sInc R n x) - sInc R n (gmAct R (pA R l hl) x) -
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
          (p1LabelBoundary R l) x := by
  rw [aVal_dF0_pA R l hl hx]
  have h0 : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
      (pA (withPin := false) R l hl) x = 0 := by
    rw [aVal_F0_pA, ite_eq_right (by omega)]
  rw [h0, map_zero, zero_add, Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
    neg_smul, one_smul, sub_eq_add_neg, sub_eq_add_neg]

private lemma aVal_F0_add {n : ℕ} (a b : (p1Alg R false).A) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (a + b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) a x +
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) b x :=
  aVal_add (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) a b x

private lemma aVal_F0_sub {n : ℕ} (a b : (p1Alg R false).A) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (a - b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) a x -
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) b x :=
  aVal_sub (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) a b x

private lemma aVal_F0_mul {n : ℕ} (a b : (p1Alg R false).A) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (a * b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) b (gmAct R a x) +
        srAct R b (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) a x) :=
  aVal_mul (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) a b x

private lemma aVal_g0_mul {n : ℕ} (a b : (p1Alg R false).A) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) (a * b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) b (gmAct R a x) +
        srAct R b (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) a x) :=
  aVal_mul (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) a b x

private lemma gmAct_mul {n : ℕ} (a b : (p1Alg R false).A) (x : (graphMod R false n).M) :
    gmAct R (a * b) x = gmAct R b (gmAct R a x) := by
  letI : Module (p1Alg R false).Aᵐᵒᵖ (graphMod R false n).M := (graphMod R false n).rmodule
  change op (a * b) • x = op b • (op a • x)
  rw [MulOpposite.op_mul, mul_smul]

private lemma gmAct_mem1 {n : ℕ} {a : (p1Alg R false).A}
    (ha : a ∈ (p1Alg R false).grading 0)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    gmAct R a x ∈ (graphMod R false (n + 1)).grading 1 := by
  have hm := (graphMod R false (n + 1)).smul_mem 1 0 x a hx ha
  rwa [add_zero] at hm

private lemma gmAct_pA_mem1 {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = 0)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    gmAct R (pA (withPin := false) R l hl) x ∈ (graphMod R false (n + 1)).grading 1 :=
  gmAct_mem1 R (by have h := (HasSpec.ofLabel (withPin := false) R l hl).deg; rwa [hd] at h) hx

private lemma srAct_zero_of_pA {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (h : p1SuccLabelImg R false (p1SuccNu R false) l = 0) (y : (succRow R false n).M) :
    srAct R (pA (withPin := false) R l hl) y = 0 := succRow_smul_zero_of_pA R l hl h y

private lemma sPt0_r1_srAct_ab {n : ℕ} (i₀ : SuccIdx) (v : Fin (graphDim0 n i₀.base) → R)
    (w : Fin 2) (k : Fin 3) :
    srAct R (pA (withPin := false) R (.abv w.castSucc k) rfl) (sPt0 R i₀ v) =
      match w with
      | 0 => if h : i₀ = .r1a k then sPt0 R .e (fun _ ↦ (h ▸ v) 0) else 0
      | 1 => if h : i₀ = .r1b k then sPt0 R .e (fun _ ↦ (h ▸ v) 0) else 0 := by
  fin_cases w
  · dsimp only [Fin.isValue, Fin.zero_eta, Fin.castSucc_zero]
    by_cases h0 : i₀ = .r1a k
    · subst h0; rw [dite_eq_left rfl]
      refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [evalMat_r0 R (.abv 0 k) rfl (succA R k) rfl]; unfold succA
        rw [evalMat_single_sPt0, dite_eq_left rfl, r0_sPt0]; split_ifs with hi
        · subst hi; rw [eP1, (graphRaw R n).action_vertexIdempotent]
          dsimp only [P1V.toFin, P1V.of]; rw [rawAt_projV, rawAt_projV]; funext j; fin_cases j; simp [rawAt]
        · rfl
      · rw [evalMat_r1 R (.abv 0 k) rfl (succA R k) rfl]; unfold succA
        rw [evalMat_single_sPt0, dite_eq_left rfl, r1_sPt0]; split_ifs with hi
        · subst hi; funext j; exact Fin.elim0 j
        · rfl
    · rw [dite_eq_right h0]
      refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [evalMat_r0 R (.abv 0 k) rfl (succA R k) rfl]; unfold succA
        rw [evalMat_single_sPt0_ne R (a := .r1a k) (i₀ := i₀) (Ne.symm h0)]; rfl
      · rw [evalMat_r1 R (.abv 0 k) rfl (succA R k) rfl]; unfold succA
        rw [evalMat_single_sPt0_ne R (a := .r1a k) (i₀ := i₀) (Ne.symm h0)]; rfl
  · dsimp only [Fin.isValue, Fin.mk_one, Fin.castSucc_one]
    by_cases h0 : i₀ = .r1b k
    · subst h0; rw [dite_eq_left rfl]
      refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [evalMat_r0 R (.abv 1 k) rfl (succB R k) rfl]; unfold succB
        rw [evalMat_single_sPt0, dite_eq_left rfl, r0_sPt0]; split_ifs with hi
        · subst hi; rw [eP1, (graphRaw R n).action_vertexIdempotent]
          dsimp only [P1V.toFin, P1V.of]; rw [rawAt_projV, rawAt_projV]; funext j; fin_cases j; simp [rawAt]
        · rfl
      · rw [evalMat_r1 R (.abv 1 k) rfl (succB R k) rfl]; unfold succB
        rw [evalMat_single_sPt0, dite_eq_left rfl, r1_sPt0]; split_ifs with hi
        · subst hi; funext j; exact Fin.elim0 j
        · rfl
    · rw [dite_eq_right h0]
      refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [evalMat_r0 R (.abv 1 k) rfl (succB R k) rfl]; unfold succB
        rw [evalMat_single_sPt0_ne R (a := .r1b k) (i₀ := i₀) (Ne.symm h0)]; rfl
      · rw [evalMat_r1 R (.abv 1 k) rfl (succB R k) rfl]; unfold succB
        rw [evalMat_single_sPt0_ne R (a := .r1b k) (i₀ := i₀) (Ne.symm h0)]; rfl

private lemma sPt0_r1_srAct_c {n : ℕ} (i₀ : SuccIdx) (v : Fin (graphDim0 n i₀.base) → R)
    (k : Fin 4) :
    srAct R (ac (withPin := false) R k) (sPt0 R i₀ v) =
      if h : i₀ = .r1c k then sPt0 R .e (fun _ ↦ (h ▸ v) 0) else 0 := by
  by_cases h0 : i₀ = .r1c k
  · subst h0; rw [dite_eq_left rfl]
    refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [evalMat_r0 R (.c k) rfl (succC R k) rfl]; unfold succC
      rw [evalMat_single_sPt0, dite_eq_left rfl, r0_sPt0]; split_ifs with hi
      · subst hi; rw [eP1, (graphRaw R n).action_vertexIdempotent]
        dsimp only [P1V.toFin, P1V.of]; rw [rawAt_projV, rawAt_projV]; funext j; fin_cases j; simp [rawAt]
      · rfl
    · rw [evalMat_r1 R (.c k) rfl (succC R k) rfl]; unfold succC
      rw [evalMat_single_sPt0, dite_eq_left rfl, r1_sPt0]; split_ifs with hi
      · subst hi; funext j; exact Fin.elim0 j
      · rfl
  · rw [dite_eq_right h0]
    refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [evalMat_r0 R (.c k) rfl (succC R k) rfl]; unfold succC
      rw [evalMat_single_sPt0_ne R (a := .r1c k) (i₀ := i₀) (Ne.symm h0)]; rfl
    · rw [evalMat_r1 R (.c k) rfl (succC R k) rfl]; unfold succC
      rw [evalMat_single_sPt0_ne R (a := .r1c k) (i₀ := i₀) (Ne.symm h0)]; rfl

private lemma aVal_F0_pa_pb_deg1 {n : ℕ} (x : (graphMod R false (n + 1)).M)
    (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pa0 R) x = 0 ∧
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pa1 R) x = 0 ∧
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pb0 R) x = 0 ∧
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pb1 R) x = 0 := by
  have hgen : ∀ (w : Fin 2) (k : Fin 2),
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
        (ah1 R * xR R * pA R (.abv w.castSucc k.castSucc) rfl) x = 0 := fun w k ↦ by
    rw [aVal_F0_mul, aVal_F0_mul, gmAct_mul,
      aVal_F0_pA_deg1 R .h1 rfl hx,
      aVal_F0_pA_deg1 R (.kron 1 true) rfl (gmAct_pA_mem1 R .h1 rfl rfl hx),
      aVal_F0_pA_deg1 R (.abv w.castSucc k.castSucc) rfl
        (gmAct_pA_mem1 R (.kron 1 true) rfl rfl (gmAct_pA_mem1 R .h1 rfl rfl hx))]
    rcases n with _ | _ | m
    · simp [srAct_zero_right]
    · simp [srAct_zero_right]
    · simp only [srAct_zero_right, add_zero, zero_add]
      fin_cases w <;> simp only [sPt0_r1_srAct_ab, Fin.isValue, Fin.zero_eta, Fin.mk_one, reduceCtorEq, ↓reduceDIte]
      · rw [dite_eq_right (fun h ↦ by have := congrArg (fun x : Fin 3 ↦ x.1) (SuccIdx.r1b.inj h); simp at this; omega)]
  exact ⟨hgen 0 0, hgen 0 1, hgen 1 0, hgen 1 1⟩

private lemma aVal_F0_xR_yR_c_deg1 {n : ℕ} (isX : Bool) (k : Fin 4)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
      (pA R (.kron 1 isX) rfl * ac R k) x = 0 := by
  rw [aVal_F0_mul, aVal_F0_pA_deg1 R (.kron 1 isX) rfl hx,
    aVal_F0_pA_deg1 R (.c k) rfl (gmAct_pA_mem1 R (.kron 1 isX) rfl rfl hx)]
  rcases n with _ | _ | m <;> cases isX <;>
    simp [srAct_zero_right, sPt0_r1_srAct_c]

private lemma aVal_F0_mul3_deg1 {n : ℕ} (l1 l2 l3 : P1Label)
    (h1 : l1.isPin = false) (h2 : l2.isPin = false) (h3 : l3.isPin = false)
    (d1 : l1.deg = 0) (d2 : l2.deg = 0)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1)
    (hz : ∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pA R l1 h1) y = 0 ∧
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pA R l2 h2) y = 0 ∧
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pA R l3 h3) y = 0) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
      (pA R l1 h1 * pA R l2 h2 * pA R l3 h3) x = 0 := by
  rw [aVal_F0_mul, aVal_F0_mul, gmAct_mul, (hz x hx).1, (hz _ (gmAct_pA_mem1 R l1 h1 d1 hx)).2.1,
    (hz _ (gmAct_pA_mem1 R l2 h2 d2 (gmAct_pA_mem1 R l1 h1 d1 hx))).2.2,
    srAct_zero_right, add_zero, srAct_zero_right, add_zero]

private lemma aVal_F0_dot3_bq0_deg1 {n : ℕ} {x : (graphMod R false (n + 1)).M}
    (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
      (dot3 R (ab R) (at_ R) (aq0 R)) x = 0 := by
  unfold dot3
  rw [aVal_add, aVal_add]
  have hk : ∀ k : Fin 3, aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
      (ab R k * at_ R * aq0 R k) x = 0 := fun k ↦
    aVal_F0_mul3_deg1 R (.abv 1 k) .t (.q 0 k) rfl rfl rfl rfl rfl hx fun y hy ↦ by
      rw [aVal_F0_pA_deg1 R (.abv 1 k) rfl hy, aVal_F0_pA_deg1 R .t rfl hy, aVal_F0_pA_deg1 R (.q 0 k) rfl hy]
      rcases n with _ | _ | m <;> simp
  rw [hk 0, hk 1, hk 2, add_zero, add_zero]

set_option maxHeartbeats 800000 in
private lemma aVal_g0_neg1_easy {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1)
    (hcase : match l with
      | .qR _ _ | .vzR _ _ | .mnR _ _ | .cR _ | .abvR 0 _ | .abvR 1 _
      | .rel1 _ | .rel2 | .rel4 _ | .rel5 _ => True
      | _ => False) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
      (pA (withPin := false) R l hl) x = 0 := by
  have hkill_tgt : ∀ v : Fin 8, l.tgt = v → graphDim1 (n + 1) v = 0 →
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) (pA R l hl) x = 0 :=
    fun v hv hd ↦ by
      rw [pA, ← aVal_ofArrow_target (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
        (mkA l hl) x]
      have hz : gmAct R (eP1 R l.tgt) x = 0 := funext fun w ↦ by
        rw [gmAct_idem]; split_ifs with hw
        · subst hw; exact Prod.ext (hx l.tgt) (funext fun j ↦ by
            have h0 : (graphRaw R (n + 1)).dim1 l.tgt = 0 := by rw [hv]; exact hd
            exact absurd j.2 (by omega))
        · rfl
      change aVal _ _ _ _ _ (gmAct R (eP1 R l.tgt) x) = 0; rw [hz, map_zero]
  cases l with
  | qR w k => exact hkill_tgt 5 rfl rfl
  | vzR w k => exact hkill_tgt 5 rfl rfl
  | mnR w isX =>
    rw [aVal_g0_pA_neg1 R (.mnR w isX) rfl rfl hx]
    have hs : srAct R (pA R (.mnR w isX) rfl) (sInc R n x) = 0 := by
      refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
      · fin_cases w <;> cases isX <;> dsimp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
          first
          | (rw [evalMat_r0 R (.mnR 0 false) rfl (succMR R false) rfl]; unfold succMR
             simp [evalMat_add, evalMat_single, aM, graphRaw_act_mn_zero, graphRaw_act_mnR_zero]; rfl)
          | (rw [evalMat_r0 R (.mnR 0 true) rfl (succMR R true) rfl]; unfold succMR
             simp [evalMat_single, graphRaw_act_mnR_zero]; rfl)
          | (rw [evalMat_r0 R (.mnR 1 false) rfl (succNR R false) rfl]; unfold succNR
             simp [evalMat_single, aNR, graphRaw_act_mnR_zero]; rfl)
          | (rw [evalMat_r0 R (.mnR 1 true) rfl (succNR R true) rfl]; unfold succNR
             simp [evalMat_add, evalMat_single, aN, aNR, graphRaw_act_mn_zero, graphRaw_act_mnR_zero]; rfl)
      · fin_cases w <;> cases isX <;> dsimp only [Fin.isValue, Fin.zero_eta, Fin.mk_one] <;>
          first
          | (rw [evalMat_r1 R (.mnR 0 false) rfl (succMR R false) rfl]; unfold succMR
             simp [evalMat_add, evalMat_single, aM, graphRaw_act_mn_zero, graphRaw_act_mnR_zero]; rfl)
          | (rw [evalMat_r1 R (.mnR 0 true) rfl (succMR R true) rfl]; unfold succMR
             simp [evalMat_single, graphRaw_act_mnR_zero]; rfl)
          | (rw [evalMat_r1 R (.mnR 1 false) rfl (succNR R false) rfl]; unfold succNR
             simp [evalMat_single, aNR, graphRaw_act_mnR_zero]; rfl)
          | (rw [evalMat_r1 R (.mnR 1 true) rfl (succNR R true) rfl]; unfold succNR
             simp [evalMat_add, evalMat_single, aN, aNR, graphRaw_act_mn_zero, graphRaw_act_mnR_zero]; rfl)
    have hg : gmAct R (pA R (.mnR w isX) rfl) x = 0 :=
      LinearMap.congr_fun (graphRaw_act_mnR_zero R (n + 1) w isX) x
    have hf : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
        (p1LabelBoundary R (.mnR w isX)) x = 0 := by
      cases isX <;> (
        dsimp only [p1LabelBoundary]; rw [aVal_F0_mul]
        first
        | rw [aVal_F0_pA_deg1 R (.kron 0 false) rfl hx,
            aVal_F0_pA_deg1 R (.mn w) rfl (gmAct_pA_mem1 R (.kron 0 false) rfl rfl hx)]
        | rw [aVal_F0_pA_deg1 R (.kron 0 true) rfl hx,
            aVal_F0_pA_deg1 R (.mn w) rfl (gmAct_pA_mem1 R (.kron 0 true) rfl rfl hx)]
        rcases n with _ | _ | m <;> simp [srAct_zero_right])
    rw [hs, hg, hf, map_zero, sub_zero, sub_zero]
  | cR k =>
    rw [aVal_g0_pA_neg1 R (.cR k) rfl rfl hx, srAct_zero_of_pA R (.cR k) rfl rfl,
      show gmAct R (pA R (.cR k) rfl) x = 0 from LinearMap.congr_fun (graphRaw_act_cR_zero R (n + 1) k) x,
      map_zero, sub_zero, zero_sub, neg_eq_zero]
    fin_cases k <;> (
      dsimp only [p1LabelBoundary, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      try rw [aVal_sub]
      simp only [xR, yR, aVal_F0_xR_yR_c_deg1 R true _ hx, aVal_F0_xR_yR_c_deg1 R false _ hx, sub_self])
  | abvR w k =>
    fin_cases w
    · dsimp only [Fin.isValue, Fin.zero_eta] at *
      rcases n with _ | _ | m
      · exact hkill_tgt 2 rfl rfl
      · exact hkill_tgt 2 rfl rfl
      · rw [aVal_g0_pA_neg1 R (.abvR 0 k) rfl rfl hx,
          srAct_zero_of_pA R (.abvR 0 k) rfl rfl, zero_sub]
        fin_cases k
        · dsimp only [Fin.isValue, Fin.zero_eta, p1LabelBoundary]
          rw [aVal_F0_mul, aVal_F0_yR_deg1 R hx,
            aVal_F0_pA_zero_deg1 R (.abv 0 0) rfl (gmAct_pA_mem1 R (.kron 1 false) rfl rfl hx) trivial,
            zero_add, show pA R (.abv 0 0) rfl = pA (withPin := false) R (.abv (0 : Fin 2).castSucc 0) rfl from rfl,
            sPt0_r1_srAct_ab, dite_eq_left rfl]
          have hne : ∀ v : Fin 8, v ≠ 4 → gmAct R (pA (withPin := false) R (.abvR 0 0) rfl) x v = 0 :=
            fun v hv ↦ by rw [gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_ne hv]
          have hne0 := hne 0 (by decide); have hne1 := hne 1 (by decide)
          have hne2 := hne 2 (by decide); have hne3 := hne 3 (by decide)
          have hne5 := hne 5 (by decide); have hne6 := hne 6 (by decide); have hne7 := hne 7 (by decide)
          refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
          · rw [r0_sub, r0_neg, r0_sInc, r0_sPt0, r0_zero]
            cases i with
            | e =>
              funext j; simp only [Pi.sub_apply, Pi.neg_apply, sInc0, ↓reduceDIte, Pi.zero_apply,
                gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_self, P1Label.deg, P1Label.tgt,
                Int.reduceNeg, Int.reduceEq, graphAct10, mkLM, Fin.val_zero,
                LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
              ring
            | r1q =>
              rw [dite_eq_right (by decide), sub_zero, neg_eq_zero]
              rcases m with _ | m' <;> simp [sInc0, hne3] <;> rfl
            | _ =>
              dsimp only [sInc0]
              simp only [reduceCtorEq, ↓reduceDIte, sub_zero, neg_eq_zero,
                hne0, hne1, hne2, hne3, hne5, hne6, hne7, Prod.fst_zero, Prod.snd_zero,
                Pi.zero_apply, neg_zero, ite_self] <;>
                first | rfl | (funext j; first | exact Fin.elim0 j | simp)
          · rw [r1_sub, r1_neg, r1_sInc, r1_sPt0, r1_zero, sub_zero, neg_eq_zero]
            cases i <;> simp [sInc1, hne0, hne1, hne2, hne3, hne5, hne6, hne7] <;> rfl
        all_goals
          rw [show gmAct R (pA R (.abvR 0 _) rfl) x = 0 from
              LinearMap.congr_fun (graphRaw_act_abvR0_ne0 R (m + 3) _ (by decide)) x,
            map_zero, neg_zero, zero_sub, neg_eq_zero]
          dsimp only [p1LabelBoundary, xR, yR, Fin.isValue]
          try rw [aVal_sub]
          repeat rw [aVal_F0_mul]
          try rw [aVal_F0_pA_deg1 R (.kron 1 true) rfl hx]
          try rw [aVal_F0_pA_deg1 R (.kron 1 false) rfl hx]
          try rw [aVal_F0_pA_deg1 R (.abv 0 _) rfl (gmAct_pA_mem1 R (.kron 1 true) rfl rfl hx)]
          try rw [aVal_F0_pA_deg1 R (.abv 0 _) rfl (gmAct_pA_mem1 R (.kron 1 false) rfl rfl hx)]
          simp [show ∀ j : Fin 3, pA (withPin := false) R (.abv 0 j) rfl = pA R (.abv (0 : Fin 2).castSucc j) rfl from fun _ ↦ rfl,
            sPt0_r1_srAct_ab]
    · dsimp only [Fin.isValue, Fin.mk_one] at *
      rcases n with _ | _ | m
      · exact hkill_tgt 2 rfl rfl
      · exact hkill_tgt 2 rfl rfl
      · rw [aVal_g0_pA_neg1 R (.abvR 1 k) rfl rfl hx,
          srAct_zero_of_pA R (.abvR 1 k) rfl rfl, zero_sub]
        fin_cases k
        · dsimp only [Fin.isValue, Fin.zero_eta]
          rw [show gmAct R (pA R (.abvR 1 0) rfl) x = 0 from
              LinearMap.congr_fun (graphRaw_act_abvR1_ne3 R (m + 3) 0 (by decide)) x,
            map_zero, neg_zero, zero_sub, neg_eq_zero]
          dsimp only [p1LabelBoundary]; rw [aVal_F0_mul, aVal_F0_yR_deg1 R hx,
            aVal_F0_pA_zero_deg1 R (.abv 1 0) rfl (gmAct_pA_mem1 R (.kron 1 false) rfl rfl hx) trivial,
            zero_add, show pA R (.abv 1 0) rfl = pA (withPin := false) R (.abv (1 : Fin 2).castSucc 0) rfl from rfl, sPt0_r1_srAct_ab]
          simp
        · dsimp only [Fin.isValue, Fin.mk_one]
          rw [show gmAct R (pA R (.abvR 1 1) rfl) x = 0 from
              LinearMap.congr_fun (graphRaw_act_abvR1_ne3 R (m + 3) 1 (by decide)) x,
            map_zero, neg_zero, zero_sub, neg_eq_zero]
          dsimp only [p1LabelBoundary]; rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul,
            aVal_F0_xR_deg1 R hx, aVal_F0_yR_deg1 R hx,
            aVal_F0_pA_zero_deg1 R (.abv 1 0) rfl (gmAct_pA_mem1 R (.kron 1 true) rfl rfl hx) trivial,
            aVal_F0_pA_zero_deg1 R (.abv 1 1) rfl (gmAct_pA_mem1 R (.kron 1 false) rfl rfl hx) trivial,
            show pA R (.abv 1 0) rfl = pA (withPin := false) R (.abv (1 : Fin 2).castSucc 0) rfl from rfl,
            show pA R (.abv 1 1) rfl = pA (withPin := false) R (.abv (1 : Fin 2).castSucc 1) rfl from rfl,
            sPt0_r1_srAct_ab, sPt0_r1_srAct_ab]
          simp
        · dsimp only [Fin.isValue, Fin.reduceFinMk]
          rw [show gmAct R (pA R (.abvR 1 2) rfl) x = 0 from
              LinearMap.congr_fun (graphRaw_act_abvR1_ne3 R (m + 3) 2 (by decide)) x,
            map_zero, neg_zero, zero_sub, neg_eq_zero]
          dsimp only [p1LabelBoundary]; rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul,
            aVal_F0_xR_deg1 R hx, aVal_F0_yR_deg1 R hx,
            aVal_F0_pA_zero_deg1 R (.abv 1 1) rfl (gmAct_pA_mem1 R (.kron 1 true) rfl rfl hx) trivial,
            aVal_F0_pA_zero_deg1 R (.abv 1 2) rfl (gmAct_pA_mem1 R (.kron 1 false) rfl rfl hx) trivial,
            show pA R (.abv 1 1) rfl = pA (withPin := false) R (.abv (1 : Fin 2).castSucc 1) rfl from rfl,
            show pA R (.abv 1 2) rfl = pA (withPin := false) R (.abv (1 : Fin 2).castSucc 2) rfl from rfl,
            sPt0_r1_srAct_ab, sPt0_r1_srAct_ab]
          simp
        · dsimp only [Fin.isValue, Fin.reduceFinMk, p1LabelBoundary]
          rw [aVal_F0_mul, aVal_F0_xR_deg1 R hx,
            aVal_F0_pA_zero_deg1 R (.abv 1 2) rfl (gmAct_pA_mem1 R (.kron 1 true) rfl rfl hx) trivial,
            zero_add, show pA R (.abv 1 2) rfl = pA (withPin := false) R (.abv (1 : Fin 2).castSucc 2) rfl from rfl,
            sPt0_r1_srAct_ab, dite_eq_left rfl]
          have hne : ∀ v : Fin 8, v ≠ 4 → gmAct R (pA (withPin := false) R (.abvR 1 3) rfl) x v = 0 :=
            fun v hv ↦ by rw [gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_ne hv]
          have hne0 := hne 0 (by decide); have hne1 := hne 1 (by decide)
          have hne2 := hne 2 (by decide); have hne3 := hne 3 (by decide)
          have hne5 := hne 5 (by decide); have hne6 := hne 6 (by decide); have hne7 := hne 7 (by decide)
          refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
          · rw [r0_sub, r0_neg, r0_sInc, r0_sPt0, r0_zero]
            cases i with
            | e =>
              funext j; simp only [Pi.sub_apply, Pi.neg_apply, sInc0, ↓reduceDIte, Pi.zero_apply,
                gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_self, P1Label.deg, P1Label.tgt,
                Int.reduceNeg, Int.reduceEq, graphAct10, mkLM,
                show ((3 : Fin 4) : ℕ) = 3 from rfl,
                LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
              ring
            | r1q =>
              rw [dite_eq_right (by decide), sub_zero, neg_eq_zero]
              rcases m with _ | m' <;> simp [sInc0, hne3] <;> rfl
            | _ =>
              dsimp only [sInc0]
              simp only [reduceCtorEq, ↓reduceDIte, sub_zero, neg_eq_zero,
                hne0, hne1, hne2, hne3, hne5, hne6, hne7, Prod.fst_zero, Prod.snd_zero,
                Pi.zero_apply, neg_zero, ite_self] <;>
                first | rfl | (funext j; first | exact Fin.elim0 j | simp)
          · rw [r1_sub, r1_neg, r1_sInc, r1_sPt0, r1_zero, sub_zero, neg_eq_zero]
            cases i <;> simp [sInc1, hne0, hne1, hne2, hne3, hne5, hne6, hne7] <;> rfl
    · exact hcase.elim
  | rel1 k =>
    have hsr0 : srAct R (pA R (.rel1 k) rfl) (sInc R n x) = 0 :=
      succRow_smul_zero_of_pA R (.rel1 k) rfl (by simp [p1SuccLabelImg]) _
    rw [aVal_g0_pA_neg1 R (.rel1 k) rfl rfl hx, hsr0,
      show gmAct R (pA R (.rel1 k) rfl) x = 0 from LinearMap.congr_fun (graphRaw_act_rel1_zero R (n + 1) k) x,
      map_zero, sub_zero, zero_sub, neg_eq_zero]
    fin_cases k <;> (
      dsimp only [p1LabelBoundary, Fin.isValue]
      rw [mul_assoc, aVal_F0_mul, aVal_F0_pA_deg1 R .h1 rfl hx,
        aVal_F0_xR_yR_c_deg1 R true _ (gmAct_pA_mem1 R .h1 rfl rfl hx)]
      rcases n with _ | _ | m <;> simp [srAct_zero_right])
  | rel2 =>
    rw [aVal_g0_pA_neg1 R .rel2 rfl rfl hx]
    have hf : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
        (p1LabelBoundary R .rel2) x = 0 := by
      dsimp only [p1LabelBoundary]; unfold dot3 dot4
      have hz0 : ∀ (l1 l3 : P1Label) (h1 : l1.isPin = false) (h3 : l3.isPin = false),
          l1.deg = 0 →
          (∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
            aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pA R l1 h1) y = 0) →
          (∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
            aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pA R l3 h3) y = 0) →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
            (pA R l1 h1 * at_ (withPin := false) R * pA R l3 h3) x = 0 := fun l1 l3 h1 h3 d1 z1 z3 ↦
        aVal_F0_mul3_deg1 R l1 .t l3 h1 rfl h3 d1 rfl hx fun y hy ↦
          ⟨z1 y hy, by rw [aVal_F0_pA_deg1 R .t rfl hy]; rcases n with _ | _ | m <;> rfl, z3 y hy⟩
      have ha : ∀ j : Fin 3, ∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (aa R j) y = 0 := fun j y hy ↦ by
        rw [aa, aVal_F0_pA_deg1 R (.abv 0 j) rfl hy]; rcases n with _ | _ | m <;> rfl
      have hb : ∀ j : Fin 3, ∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (ab R j) y = 0 := fun j y hy ↦ by
        rw [ab, aVal_F0_pA_deg1 R (.abv 1 j) rfl hy]; rcases n with _ | _ | m <;> rfl
      have hc : ∀ j : Fin 4, ∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (ac R j) y = 0 := fun j y hy ↦ by
        rw [ac, aVal_F0_pA_deg1 R (.c j) rfl hy]; rcases n with _ | _ | m <;> rfl
      have hq0 : ∀ j : Fin 3, ∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (aq0 R j) y = 0 := fun j y hy ↦ by
        rw [aq0, aVal_F0_pA_deg1 R (.q 0 j) rfl hy]; rcases n with _ | _ | m <;> rfl
      have hq1 : ∀ j : Fin 3, ∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (aq1 R j) y = 0 := fun j y hy ↦ by
        rw [aq1, aVal_F0_pA_deg1 R (.q 1 j) rfl hy]; rcases n with _ | _ | m <;> rfl
      have hV : ∀ j : Fin 4, ∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (aV R j) y = 0 := fun j y hy ↦ by
        rw [aV, aVal_F0_pA_deg1 R (.vz 0 j) rfl hy]; rcases n with _ | _ | m <;> rfl
      rw [aVal_F0_sub, aVal_F0_add, aVal_F0_add, aVal_F0_add, aVal_F0_add, aVal_F0_add,
          aVal_F0_add, aVal_F0_add, aVal_F0_add,
          hz0 _ _ rfl rfl rfl (ha 0) (hq0 0), hz0 _ _ rfl rfl rfl (ha 1) (hq0 1), hz0 _ _ rfl rfl rfl (ha 2) (hq0 2),
          hz0 _ _ rfl rfl rfl (hb 0) (hq1 0), hz0 _ _ rfl rfl rfl (hb 1) (hq1 1), hz0 _ _ rfl rfl rfl (hb 2) (hq1 2),
          hz0 _ _ rfl rfl rfl (hc 0) (hV 0), hz0 _ _ rfl rfl rfl (hc 1) (hV 1),
          hz0 _ _ rfl rfl rfl (hc 2) (hV 2), hz0 _ _ rfl rfl rfl (hc 3) (hV 3)]
      simp
    rw [hf, sub_zero, sub_eq_zero]
    have hne : ∀ v : Fin 8, v ≠ 6 → gmAct R (pA (withPin := false) R .rel2 rfl) x v = 0 :=
      fun v hv ↦ by rw [gmAct_pA, (graphRaw R (n + 1)).labelEnd_apply_ne hv]
    refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [evalMat_r0 R .rel2 rfl (succRel2 R) rfl, r0_sInc]; unfold succRel2
      rw [evalMat_single]
      by_cases hi : i = .q0
      · subst hi; rw [ite_eq_left rfl, eP1, (graphRaw R n).action_vertexIdempotent, row_ent_eq_rawAt, r0_sInc]
        dsimp only [P1V.toFin, P1V.of]; rw [rawAt_projV, rawAt_projV]
        funext j; simp only [rawAt, ↓reduceDIte, sInc0]
        rw [gmAct_pA, (graphRaw R (n + 1)).labelEnd_apply_self, dite_eq_right (by decide),
          dite_eq_left (rfl : P1Label.rel2.deg = -1)]
        rcases n with _ | _ | _ | m' <;> simp [graphAct10, mkLM]
        all_goals first | rfl | (intro hp hq; omega) | (split_ifs <;> rfl)
      · rw [ite_eq_right hi]
        have h0 : ∀ v : Fin 8, v ≠ 6 → gmAct R (pA (withPin := false) R .rel2 rfl) x v = 0 := hne
        funext j; cases i <;> try exact (hi rfl).elim
        all_goals rcases n with _ | _ | _ | _ <;>
          simp [sInc0, h0 0 (by decide), h0 1 (by decide), h0 2 (by decide),
            h0 3 (by decide), h0 4 (by decide), h0 5 (by decide), h0 7 (by decide)]
        all_goals first | exact Fin.elim0 j | rfl | (split_ifs <;> rfl) | (simp; done)
    · rw [evalMat_r1 R .rel2 rfl (succRel2 R) rfl, r1_sInc]; unfold succRel2
      rw [evalMat_single]; by_cases hi : i = .q0
      · subst hi; funext j; exact Fin.elim0 j
      · rw [ite_eq_right hi]
        funext j; cases i <;> try exact (hi rfl).elim
        all_goals rcases n with _ | _ | _ <;> simp [sInc1, hne 0 (by decide), hne 1 (by decide)]
        all_goals first | exact Fin.elim0 j | rfl | (split_ifs <;> rfl)
  | rel4 k =>
    rw [aVal_g0_pA_neg1 R (.rel4 k) rfl rfl hx]
    have hs : srAct R (ar4 R k) (sInc R n x) = 0 :=
      row_ext R
        (fun i ↦ by rw [evalMat_r0 R (.rel4 k) rfl (succRel4 R k) rfl]; unfold succRel4
                    simp [evalMat_single, graphRaw_act_r4Ent_zero]; rfl)
        (fun i ↦ by rw [evalMat_r1 R (.rel4 k) rfl (succRel4 R k) rfl]; unfold succRel4
                    simp [evalMat_single, graphRaw_act_r4Ent_zero]; rfl)
    have hg : gmAct R (ar4 R k) x = 0 :=
      LinearMap.congr_fun (graphRaw_act_rel4_zero R (n + 1) k) x
    have hf : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
        (lhs4 R k) x = 0 := by
      have hp := aVal_F0_pa_pb_deg1 R x hx
      have hterm : ∀ (p : pathAlgebra R (P1V false)) (q : P1Label) (hq : q.isPin = false),
          (∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
            aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pA R q hq) y = 0) →
          p ∈ gradeBy R (p1DiagDeg (withPin := false)) 0 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) p x = 0 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
            (p * at_ (withPin := false) R * pA R q hq) x = 0 := fun p q hq hqz hpd hp0 ↦ by
        have hpx : gmAct R p x ∈ (graphMod R false (n + 1)).grading 1 := gmAct_mem1 R hpd hx
        rw [aVal_F0_mul, aVal_F0_mul, gmAct_mul, hp0, srAct_zero_right, add_zero,
          aVal_F0_pA_deg1 R .t rfl hpx, hqz _ (gmAct_pA_mem1 R .t rfl rfl hpx)]
        rcases n with _ | _ | m <;> simp [srAct_zero_right]
      have hq : ∀ (w : Fin 2) (j : Fin 3) y, y ∈ (graphMod R false (n + 1)).grading 1 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pA R (.q w j) rfl) y = 0 :=
        fun w j y hy ↦ by rw [aVal_F0_pA_deg1 R (.q w j) rfl hy]; rcases n with _ | _ | m <;> rfl
      have hvz : ∀ (w : Fin 2) (j : Fin 4) y, y ∈ (graphMod R false (n + 1)).grading 1 →
          aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (pA R (.vz w j) rfl) y = 0 :=
        fun w j y hy ↦ by rw [aVal_F0_pA_deg1 R (.vz w j) rfl hy]; rcases n with _ | _ | m <;> rfl
      unfold lhs4
      rw [aVal_F0_add, aVal_F0_sub, aVal_F0_add, aVal_F0_add, aVal_F0_add]
      simp only [aq0, aq1, aV, aZ]
      rw [hterm (aM R) _ rfl (hq 0 _) (HasSpec.ofLabel R (.mn 0) rfl).deg
            (by rw [aM, aVal_F0_pA_deg1 R (.mn 0) rfl hx]; rcases n with _ | _ | m <;> rfl),
          hterm (aN R) _ rfl (hq 1 _) (HasSpec.ofLabel R (.mn 1) rfl).deg
            (by rw [aN, aVal_F0_pA_deg1 R (.mn 1) rfl hx]; rcases n with _ | _ | m <;> rfl),
          hterm (pa0 R) _ rfl (hvz 0 _) (c0_pa0 R).spec.deg hp.1,
          hterm (pa1 R) _ rfl (hvz 0 _) (c0_pa1 R).spec.deg hp.2.1,
          hterm (pb0 R) _ rfl (hvz 1 _) (c0_pb0 R).spec.deg hp.2.2.1,
          hterm (pb1 R) _ rfl (hvz 1 _) (c0_pb1 R).spec.deg hp.2.2.2]
      simp
    rw [show pA R (.rel4 k) rfl = ar4 R k from rfl, hs, hg, map_zero, sub_zero, zero_sub, neg_eq_zero]
    exact hf
  | rel5 k =>
    have har5 : ((graphRaw R n).action false (ar5 (withPin := false) R k)).unop = 0 :=
      graphRaw_act_zero_of_label R n (.rel5 k) rfl
        (graphRaw_labelEnd_eq_zero' R n (.rel5 k) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))
    have har5' : ((graphRaw R (n + 1)).action false (ar5 (withPin := false) R k)).unop = 0 :=
      graphRaw_act_zero_of_label R (n + 1) (.rel5 k) rfl
        (graphRaw_labelEnd_eq_zero' R (n + 1) (.rel5 k) (fun h ↦ by simp [P1Label.deg] at h) (fun _ ↦ rfl))
    rw [aVal_g0_pA_neg1 R (.rel5 k) rfl rfl hx]
    have hs : srAct R (ar5 R k) (sInc R n x) = 0 :=
      row_ext R
        (fun i ↦ by rw [evalMat_r0 R (.rel5 k) rfl (succRel5 R k) rfl]; unfold succRel5
                    simp [evalMat_single, map_add, MulOpposite.unop_add, P1ZeroDiffRaw.action_mul,
                      har5, graphRaw_act_iotaRX_zero]; rfl)
        (fun i ↦ by rw [evalMat_r1 R (.rel5 k) rfl (succRel5 R k) rfl]; unfold succRel5
                    simp [evalMat_single, map_add, MulOpposite.unop_add, P1ZeroDiffRaw.action_mul,
                      har5, graphRaw_act_iotaRX_zero]; rfl)
    have hg : gmAct R (ar5 R k) x = 0 := LinearMap.congr_fun har5' x
    have hiota : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
        (aiota1 R * ac R k * at_ R) x = 0 :=
      aVal_F0_mul3_deg1 R .iota1 (.c k) .t rfl rfl rfl rfl rfl hx fun y hy ↦ by
        rw [aVal_F0_pA_deg1 R .iota1 rfl hy, aVal_F0_pA_deg1 R (.c k) rfl hy, aVal_F0_pA_deg1 R .t rfl hy]
        rcases n with _ | _ | m <;> simp
    have hp := aVal_F0_pa_pb_deg1 R x hx
    have hpg : ∀ (p : pathAlgebra R (P1V false)), p ∈ gradeBy R (p1DiagDeg (withPin := false)) 0 →
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) p x = 0 →
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) (p * ag (withPin := false) R) x = 0 :=
      fun p hpd hp0 ↦ by
        rw [aVal_F0_mul, hp0, srAct_zero_right, add_zero, aVal_F0_pA_deg1 R .g rfl (gmAct_mem1 R hpd hx)]
        rcases n with _ | _ | m <;> rfl
    rw [show pA R (.rel5 k) rfl = ar5 R k from rfl, hs, hg, map_zero, sub_zero, zero_sub, neg_eq_zero]
    fin_cases k
    · exact hiota
    · dsimp only [p1LabelBoundary, Fin.isValue, Fin.mk_one] at hiota ⊢
      rw [aVal_F0_sub, hiota, hpg _ (c0_pa0 R).spec.deg hp.1, sub_self]
    · exact hiota
    · dsimp only [p1LabelBoundary, Fin.isValue, Fin.reduceFinMk] at hiota ⊢
      rw [aVal_F0_sub, hiota, hpg _ (c0_pa1 R).spec.deg hp.2.1, sub_self]
  | _ => exact hcase.elim

private lemma aVal_g0_add {n : ℕ} (a b : (p1Alg R false).A) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) (a + b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) a x +
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) b x :=
  aVal_add (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) a b x

private lemma aVal_g0_sub {n : ℕ} (a b : (p1Alg R false).A) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) (a - b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) a x -
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) b x :=
  aVal_sub (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) a b x

private lemma aVal_g0_neg {n : ℕ} (a : (p1Alg R false).A) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) (-a) x =
      -aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) a x :=
  aVal_neg (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) a x

private lemma aVal_g0_mul_deg0 {n : ℕ} (l1 l2 : P1Label)
    (h1 : l1.isPin = false) (h2 : l2.isPin = false) (d1 : l1.deg = 0) (d2 : l2.deg = 0)
    (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
      (pA R l1 h1 * pA R l2 h2) x = 0 := by
  rw [aVal_g0_mul, aVal_g0_deg0 R l1 h1 d1, aVal_g0_deg0 R l2 h2 d2, srAct_zero_right, add_zero]

private lemma aVal_g0_mul3_deg0 {n : ℕ} (l1 l2 l3 : P1Label)
    (h1 : l1.isPin = false) (h2 : l2.isPin = false) (h3 : l3.isPin = false)
    (d1 : l1.deg = 0) (d2 : l2.deg = 0) (d3 : l3.deg = 0)
    (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
      (pA R l1 h1 * pA R l2 h2 * pA R l3 h3) x = 0 := by
  rw [aVal_g0_mul, aVal_g0_mul_deg0 R l1 l2 h1 h2 d1 d2, aVal_g0_deg0 R l3 h3 d3,
    srAct_zero_right, add_zero]

private lemma aVal_g0_dd_pA {n : ℕ} {m : ℤ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading m) :
    (succRow R false n).d (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
        (pA (withPin := false) R l hl) x) =
      m.negOnePow • aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
        (p1LabelBoundary R l) x := by
  have h := aVal_d_dd (p1F R) (graphMod R false (n + 1)) (succRow R false n) rfl (F0 R n)
    (fun z ↦ by rw [vVal_F0]; exact sD_sInc R n z) (pA (withPin := false) R l hl) hx
  rwa [show (p1F R).algebra.d (pA R l hl) = p1LabelBoundary R l from p1Alg_d_pA R l hl] at h

private lemma aVal_g0_cut {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (x : (graphMod R false (n + 1)).M) :
    srAct R (eP1 (withPin := false) R l.src)
        (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
          (pA (withPin := false) R l hl) x) =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
        (pA (withPin := false) R l hl) x :=
  aVal_ofArrow_source (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
    ⟨l, Or.inr hl, rfl, rfl⟩ x

private lemma aVal_g0_cutIn {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
        (pA (withPin := false) R l hl) (gmAct R (eP1 (withPin := false) R l.tgt) x) =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
        (pA (withPin := false) R l hl) x :=
  aVal_ofArrow_target (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
    ⟨l, Or.inr hl, rfl, rfl⟩ x

private lemma sPt0_r0c_srAct_k1 {n : ℕ} (k : Fin 3) (v : Fin (graphDim0 n 4) → R) (isX : Bool)
    (i : SuccIdx) :
    r0 (srAct R (pA (withPin := false) R (.kron 1 isX) rfl) (sPt0 R (.r0c k) v)) i =
      if h : i = .r1c (if isX then k.castSucc else k.succ) then h ▸ v else 0 := by
  cases isX with
  | true =>
    rw [evalMat_r0 R (.kron 1 true) rfl (succXR R) rfl]; unfold succXR
    simp only [evalMat_add, evalMat_sum, Fin.sum_univ_two, Fin.sum_univ_three, Pi.add_apply, Prod.fst_add,
      evalMat_single_sPt0, reduceCtorEq, ↓reduceDIte, Prod.fst_zero, Pi.zero_apply, add_zero, zero_add]
    fin_cases k
    · simp only [Fin.isValue, Fin.zero_eta, SuccIdx.r0c.injEq, Fin.reduceEq, ↓reduceDIte, ↓reduceIte,
        eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of, rawAt_projV, rawAt,
        Prod.fst_zero, Pi.zero_apply, add_zero, zero_add]
      by_cases hi : i = .r1c 0
      · subst hi; simp [rawAt]
      · by_cases hq : i = .r1q
        · subst hq; simp [aVR, graphRaw_act_vzR_zero]
        · simp [hi, hq]
    · simp only [Fin.isValue, Fin.mk_one, SuccIdx.r0c.injEq, Fin.reduceEq, ↓reduceDIte, ↓reduceIte,
        eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of, rawAt_projV, rawAt,
        Prod.fst_zero, Pi.zero_apply, add_zero, zero_add]
      by_cases hi : i = .r1c 1
      · subst hi; simp [rawAt]
      · by_cases hq : i = .r1q
        · subst hq; simp [aVR, graphRaw_act_vzR_zero]
        · simp [hi, hq]
    · simp only [Fin.isValue, Fin.reduceFinMk, SuccIdx.r0c.injEq, Fin.reduceEq, ↓reduceDIte, ↓reduceIte,
        eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of, rawAt_projV, rawAt,
        Prod.fst_zero, Pi.zero_apply, add_zero, zero_add]
      by_cases hi : i = .r1c 2
      · subst hi; simp [rawAt]
      · by_cases hq : i = .r1q
        · subst hq; simp [aVR, graphRaw_act_vzR_zero]
        · simp [hi, hq]
  | false =>
    rw [evalMat_r0 R (.kron 1 false) rfl (succYR R) rfl]; unfold succYR
    simp only [evalMat_add, evalMat_sum, Fin.sum_univ_two, Fin.sum_univ_three, Pi.add_apply, Prod.fst_add,
      evalMat_single_sPt0, reduceCtorEq, ↓reduceDIte, Prod.fst_zero, Pi.zero_apply, add_zero, zero_add]
    fin_cases k
    · simp only [Fin.isValue, Fin.zero_eta, SuccIdx.r0c.injEq, Fin.reduceEq, ↓reduceDIte, ↓reduceIte,
        eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of, rawAt_projV, rawAt,
        Prod.fst_zero, Pi.zero_apply, add_zero, zero_add]
      by_cases hi : i = .r1c 1
      · subst hi; simp [rawAt]
      · simp [hi]
    · simp only [Fin.isValue, Fin.mk_one, SuccIdx.r0c.injEq, Fin.reduceEq, ↓reduceDIte, ↓reduceIte,
        eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of, rawAt_projV, rawAt,
        Prod.fst_zero, Pi.zero_apply, add_zero, zero_add]
      by_cases hi : i = .r1c 2
      · subst hi; simp [rawAt]
      · simp [hi]
    · simp only [Fin.isValue, Fin.reduceFinMk, SuccIdx.r0c.injEq, Fin.reduceEq, ↓reduceDIte, ↓reduceIte,
        eP1, P1ZeroDiffRaw.action_vertexIdempotent, P1V.toFin, P1V.of, rawAt_projV, rawAt,
        Prod.fst_zero, Pi.zero_apply, add_zero, zero_add]
      by_cases hi : i = .r1c 3
      · subst hi; simp [rawAt]
      · simp [hi]

set_option maxHeartbeats 800000 in
/-- `aVal g0` vanishes on `h0, iotaR0, iotaRX, iotaRY` evaluated on `X^1`. -/
private lemma aVal_g0_h0_iotaR {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1)
    (hcase : l = .h0 ∨ l = .iotaR0 ∨ l = .iotaRX ∨ l = .iotaRY) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
      (pA (withPin := false) R l hl) x = 0 := by
  have hdeg : l.deg = -1 := by rcases hcase with rfl | rfl | rfl | rfl <;> rfl
  have hsrc : l.src = 3 := by rcases hcase with rfl | rfl | rfl | rfl <;> rfl
  have hmem0 : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
      (pA R l hl) x ∈ (succRow R false n).grading 0 := by
    have h := aVal_g0_pA_mem R l hl hx; rwa [hdeg, add_neg_cancel] at h
  have hdy : (succRow R false n).d (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n)
      (g0 R n) (pA R l hl) x) = 0 := by
    rw [aVal_g0_dd_pA R l hl hx]
    rcases hcase with rfl | rfl | rfl | rfl <;> dsimp only [p1LabelBoundary]
    · rw [aVal_g0_sub, aVal_g0_mul3_deg0 R (.kron 0 false) .h1 (.kron 1 true) rfl rfl rfl rfl rfl rfl,
        aVal_g0_mul3_deg0 R (.kron 0 true) .h1 (.kron 1 false) rfl rfl rfl rfl rfl rfl, sub_self, smul_zero]
    · rw [aVal_g0_sub, aVal_g0_mul_deg0 R .iota00 (.kron 1 true) rfl rfl rfl rfl,
        aVal_g0_mul_deg0 R .iota01 (.kron 1 false) rfl rfl rfl rfl, sub_self, smul_zero]
    · rw [aVal_g0_sub, aVal_g0_mul_deg0 R .iota01 (.kron 1 true) rfl rfl rfl rfl,
        aVal_g0_mul_deg0 R (.kron 0 true) .iota1 rfl rfl rfl rfl, sub_self, smul_zero]
    · rw [aVal_g0_sub, aVal_g0_mul_deg0 R .iota00 (.kron 1 false) rfl rfl rfl rfl,
        aVal_g0_mul_deg0 R (.kron 0 false) .iota1 rfl rfl rfl rfl, sub_self, smul_zero]
  set y := aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) (pA R l hl) x
  have hcut : ∀ i : SuccIdx, i.vert ≠ 3 → r0 y i = 0 := fun i hi ↦ by
    dsimp only [y]; rw [← aVal_g0_cut R l hl x, hsrc, succRow_r0_idem, ite_eq_right hi]
  have hcut1 : ∀ i : SuccIdx, i.vert ≠ 3 → r1 y i = 0 := fun i hi ↦ by
    dsimp only [y]; rw [← aVal_g0_cut R l hl x, hsrc, succRow_r1_idem, ite_eq_right hi]
  refine succRow_eq_zero_of_deg0_cocycle R n hmem0 hdy ?_ ⟨hcut .q1x (by decide), hcut .q1y (by decide)⟩
  have hr1q : r0 y .r1q = 0 := ((mem_succRow_grading_iff R).mp hmem0 .r1q).1 (by decide)
  have hy_eq : ∀ i : SuccIdx, r0 y i =
      r0 (srAct R (pA R l hl) (sInc R n x)) i - sInc0 R n (gmAct R (pA R l hl) x) i -
        r0 (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
          (p1LabelBoundary R l) x) i := fun i ↦ by
    dsimp only [y]; rw [aVal_g0_pA_neg1 R l hl hdeg hx, r0_sub, r0_sub, r0_sInc]
  funext v; by_cases hv : v = 3
  · subst hv; ext j
    · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun, gm_zero, Prod.fst_zero, Pi.zero_apply]
      rcases n with _ | _ | m
      · have hx0 : x = 0 := funext fun w ↦ Prod.ext (hx w) (funext fun k ↦ by fin_cases w <;> exact Fin.elim0 k)
        subst hx0; simp [y, r0_zero]
      · -- `n = 1`, `X = L_2`
        have hs0 : ∀ (M : SMat (withPin := false) R) (hM : p1SuccLabelImg R false (p1SuccNu R false) l = sToUMat R false M)
            (i : SuccIdx), r0 (srAct R (pA R l hl) (sInc R 1 x)) i =
              (evalMat R M (sPt0 (n := 1) R .p0r (-(x 0).2)) i i.base).1 := fun M hM i ↦ by
          rw [show srAct R (pA R l hl) (sInc R 1 x) =
              srAct R (pA R l hl) (srAct R (eP1 R 0) (sInc R 1 x)) from by
            have ht : l.tgt = 0 := by rcases hcase with rfl | rfl | rfl | rfl <;> rfl
            rw [← srAct_pA_cutIn R l hl, ht]]
          rw [show srAct R (eP1 R 0) (sInc R 1 x) = sPt0 (n := 1) R .p0r (-(x 0).2) from
            row_ext R (fun a ↦ by
              rw [succRow_r0_idem, r0_sInc, r0_sPt0]
              cases a <;> simp [SuccIdx.vert, sInc0])
              (fun a ↦ funext fun k ↦ by cases a <;> exact Fin.elim0 k)]
          exact evalMat_r0 R l hl M hM _ i
        have hf0_1 : aVal (p1F R) (graphMod R false 2) (succRow R false 1) (F0 R 1)
            (p1LabelBoundary R l) x =
            match l with
            | .iotaR0 => sPt0 (n := 1) R (.r1c 0) (fun _ ↦ -(x 0).2 0)
            | .iotaRY => sPt0 (n := 1) R (.r1c 1) (fun _ ↦ -(x 0).2 0)
            | _ => 0 := by
          rcases hcase with rfl | rfl | rfl | rfl <;> dsimp only [p1LabelBoundary]
          · rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul, aVal_F0_mul, aVal_F0_mul, gmAct_mul, gmAct_mul,
              aVal_F0_pA_deg1 R (.kron 0 false) rfl hx, aVal_F0_pA_deg1 R (.kron 0 true) rfl hx,
              aVal_F0_pA_deg1 R .h1 rfl (gmAct_pA_mem1 R (.kron 0 false) rfl rfl hx),
              aVal_F0_pA_deg1 R .h1 rfl (gmAct_pA_mem1 R (.kron 0 true) rfl rfl hx),
              aVal_F0_pA_deg1 R (.kron 1 true) rfl (gmAct_pA_mem1 R .h1 rfl rfl (gmAct_pA_mem1 R (.kron 0 false) rfl rfl hx)),
              aVal_F0_pA_deg1 R (.kron 1 false) rfl (gmAct_pA_mem1 R .h1 rfl rfl (gmAct_pA_mem1 R (.kron 0 true) rfl rfl hx))]
            simp [srAct_zero_right]
          · rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul,
              aVal_F0_pA_deg1 R .iota00 rfl hx, aVal_F0_pA_deg1 R .iota01 rfl hx,
              aVal_F0_pA_deg1 R (.kron 1 true) rfl (gmAct_pA_mem1 R .iota00 rfl rfl hx),
              aVal_F0_pA_deg1 R (.kron 1 false) rfl (gmAct_pA_mem1 R .iota01 rfl rfl hx)]
            simp only [srAct_zero_right, zero_add, add_zero, sub_zero]
            refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun k ↦ by cases i <;> exact Fin.elim0 k)
            rw [show xR R = pA R (.kron 1 true) rfl from rfl, sPt0_r0c_srAct_k1, r0_sPt0]; simp
          · rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul,
              aVal_F0_pA_deg1 R .iota01 rfl hx, aVal_F0_pA_deg1 R (.kron 0 true) rfl hx,
              aVal_F0_pA_deg1 R (.kron 1 true) rfl (gmAct_pA_mem1 R .iota01 rfl rfl hx),
              aVal_F0_pA_deg1 R .iota1 rfl (gmAct_pA_mem1 R (.kron 0 true) rfl rfl hx)]
            simp [srAct_zero_right]
          · rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul,
              aVal_F0_pA_deg1 R .iota00 rfl hx, aVal_F0_pA_deg1 R (.kron 0 false) rfl hx,
              aVal_F0_pA_deg1 R (.kron 1 false) rfl (gmAct_pA_mem1 R .iota00 rfl rfl hx),
              aVal_F0_pA_deg1 R .iota1 rfl (gmAct_pA_mem1 R (.kron 0 false) rfl rfl hx)]
            simp only [srAct_zero_right, zero_add, add_zero, sub_zero]
            refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun k ↦ by cases i <;> exact Fin.elim0 k)
            rw [show yR R = pA R (.kron 1 false) rfl from rfl, sPt0_r0c_srAct_k1, r0_sPt0]; simp
        dsimp only; split_ifs with hj
        · rw [hy_eq (.r1a 0), hf0_1]; simp only [Pi.sub_apply]
          rcases hcase with rfl | rfl | rfl | rfl
          · rw [hs0 (succH0 R) rfl]; unfold succH0 pa0
            simp only [evalMat_add, evalMat_single_sPt0, reduceCtorEq, ↓reduceDIte, ↓reduceIte,
              Pi.add_apply, Prod.fst_add, Prod.fst_zero, Pi.zero_apply, add_zero, zero_add,
              P1ZeroDiffRaw.projV_apply_self, map_neg, MulOpposite.unop_neg, LinearMap.neg_apply,
              P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, ah1, xR, aa, (graphRaw R 1).action_pA false,
              rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg, Int.reduceNeg, Int.reduceEq,
              Fin.reduceEq, map_zero, r0_zero, sub_zero, sInc0, gmAct_pA,
              (graphRaw R 2).labelEnd_apply_self, graphAct10, graphAct00, mkLM, rawAt,
              LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
            simp
          · rw [hs0 (succIotaR0 R) rfl]; unfold succIotaR0
            simp [evalMat_add, evalMat_single_sPt0, r0_sPt0, sInc0, gmAct_pA,
              (graphRaw R 2).labelEnd_apply_self, graphAct10, mkLM]
          · rw [hs0 (succIotaRX R) rfl]; unfold succIotaRX
            simp [evalMat_add, evalMat_single_sPt0, r0_zero, sInc0, gmAct_pA,
              (graphRaw R 2).labelEnd_apply_self, graphAct10]
          · rw [hs0 (succIotaRY R) rfl]; unfold succIotaRY
            simp only [evalMat_add, evalMat_single_sPt0, reduceCtorEq, ↓reduceDIte, ↓reduceIte,
              Pi.add_apply, Prod.fst_add, Prod.fst_zero, Pi.zero_apply, add_zero, zero_add,
              P1ZeroDiffRaw.projV_apply_self, P1ZeroDiffRaw.action_mul, LinearMap.comp_apply,
              aiota1, aa, (graphRaw R 1).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt,
              P1Label.deg, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero, r0_sPt0, sInc0, gmAct_pA,
              (graphRaw R 2).labelEnd_apply_self, graphAct10, graphAct00, mkLM, rawAt,
              LinearMap.coe_mk, AddHom.coe_mk, Pi.neg_apply]
            simp
        · suffices ∀ c : Fin 4, r0 y (.r1c c) 0 = 0 from this _
          intro c; rw [hy_eq (.r1c c), hf0_1]; simp only [Pi.sub_apply]
          rcases hcase with rfl | rfl | rfl | rfl
          · rw [hs0 (succH0 R) rfl]; unfold succH0
            simp [evalMat_add, evalMat_single_sPt0, r0_zero, sInc0, gmAct_pA,
              (graphRaw R 2).labelEnd_apply_self, graphAct10, mkLM]
          · rw [hs0 (succIotaR0 R) rfl]; unfold succIotaR0
            fin_cases c <;> simp [evalMat_add, evalMat_single_sPt0, r0_sPt0, sInc0, gmAct_pA,
              (graphRaw R 2).labelEnd_apply_self, graphAct10, mkLM, r1Dim0_3]
          · rw [hs0 (succIotaRX R) rfl]; unfold succIotaRX
            simp [evalMat_add, evalMat_single_sPt0, r0_zero, sInc0, gmAct_pA,
              (graphRaw R 2).labelEnd_apply_self, graphAct10]
          · rw [hs0 (succIotaRY R) rfl]; unfold succIotaRY
            fin_cases c <;> simp [evalMat_add, evalMat_single_sPt0, r0_sPt0, sInc0, gmAct_pA,
              (graphRaw R 2).labelEnd_apply_self, graphAct10, mkLM, r1Dim0_3,
              P1ZeroDiffRaw.projV_apply_self, P1ZeroDiffRaw.action_mul, aiota1, ac,
              (graphRaw R 1).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt,
              P1Label.deg, rawAt, graphAct00]
      · -- `n = m + 2`, `X = L_{m+3}`
        have hrc : ∀ c : Fin 4, r0 y (.r1c c) 0 = 0 := fun c ↦ by
          rw [hy_eq (.r1c c)]; simp only [Pi.sub_apply]
          have hf0 : r0 (aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (F0 R (m + 2))
              (p1LabelBoundary R l) x) (.r1c c) 0 = 0 := by
            rcases hcase with rfl | rfl | rfl | rfl <;> dsimp only [p1LabelBoundary]
            · rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul, aVal_F0_mul, aVal_F0_mul, gmAct_mul, gmAct_mul,
                aVal_F0_pA_zero_deg1 R (.kron 0 false) rfl hx trivial,
                aVal_F0_pA_zero_deg1 R (.kron 0 true) rfl hx trivial,
                aVal_F0_pA_zero_deg1 R .h1 rfl (gmAct_pA_mem1 R (.kron 0 false) rfl rfl hx) trivial,
                aVal_F0_pA_zero_deg1 R .h1 rfl (gmAct_pA_mem1 R (.kron 0 true) rfl rfl hx) trivial,
                aVal_F0_xR_deg1 R (gmAct_pA_mem1 R .h1 rfl rfl (gmAct_pA_mem1 R (.kron 0 false) rfl rfl hx)),
                aVal_F0_yR_deg1 R (gmAct_pA_mem1 R .h1 rfl rfl (gmAct_pA_mem1 R (.kron 0 true) rfl rfl hx))]
              simp [srAct_zero_right, r0_sub, r0_sPt0]
            · rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul,
                aVal_F0_pA_zero_deg1 R .iota00 rfl hx trivial,
                aVal_F0_pA_zero_deg1 R .iota01 rfl hx trivial,
                aVal_F0_xR_deg1 R (gmAct_pA_mem1 R .iota00 rfl rfl hx),
                aVal_F0_yR_deg1 R (gmAct_pA_mem1 R .iota01 rfl rfl hx)]
              simp [srAct_zero_right, r0_sub, r0_sPt0]
            · rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul,
                aVal_F0_pA_zero_deg1 R .iota01 rfl hx trivial,
                aVal_F0_pA_zero_deg1 R (.kron 0 true) rfl hx trivial,
                aVal_F0_xR_deg1 R (gmAct_pA_mem1 R .iota01 rfl rfl hx),
                aVal_F0_pA_zero_deg1 R .iota1 rfl (gmAct_pA_mem1 R (.kron 0 true) rfl rfl hx) trivial]
              simp [srAct_zero_right, r0_sub, r0_sPt0]
            · rw [aVal_F0_sub, aVal_F0_mul, aVal_F0_mul,
                aVal_F0_pA_zero_deg1 R .iota00 rfl hx trivial,
                aVal_F0_pA_zero_deg1 R (.kron 0 false) rfl hx trivial,
                aVal_F0_yR_deg1 R (gmAct_pA_mem1 R .iota00 rfl rfl hx),
                aVal_F0_pA_zero_deg1 R .iota1 rfl (gmAct_pA_mem1 R (.kron 0 false) rfl rfl hx) trivial]
              simp [srAct_zero_right, r0_sub, r0_sPt0]
          rw [hf0, sub_zero, sub_eq_zero]
          have hinc_p0r : TwistRow.ent (p1SuccDataU R false) (graphLocU R false (m + 2))
              (sInc R (m + 2) x) .p0r = 0 := by
            rw [row_ent_eq_rawAt, r0_sInc, r1_sInc]; exact rawAt_zero (n := m + 2) R 1
          rcases hcase with rfl | rfl | rfl | rfl
          · rw [evalMat_r0 R .h0 rfl (succH0 R) rfl]; unfold succH0
            simp [evalMat_add, evalMat_single, sInc0, gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_self, graphAct10]
          · rw [evalMat_r0 R .iotaR0 rfl (succIotaR0 R) rfl]; unfold succIotaR0
            simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
              Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, P1ZeroDiffRaw.projV_apply_self,
              row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, rawAt_elim0 (n := m + 2) R 0 rfl,
              map_add, map_sub, map_neg, MulOpposite.unop_add, MulOpposite.unop_sub, MulOpposite.unop_neg,
              P1ZeroDiffRaw.action_mul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
              LinearMap.comp_apply, graphRaw_act_cR_zero, LinearMap.zero_apply, map_zero, neg_zero,
              sub_zero, aiotaR0, ac, (graphRaw R (m + 2)).action_pA false, rawAt_labelEnd_eq,
              P1Label.src, P1Label.tgt, P1Label.deg, ↓reduceDIte, Int.reduceNeg, Int.reduceEq,
              gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_self, graphAct10, mkLM, r1Dim0_3,
              LinearMap.coe_mk, AddHom.coe_mk]
            rcases m with _ | m' <;> fin_cases c <;> simp [rawAt_projV, rawAt, graphAct10, graphAct00, mkLM, r1Dim0_3]
          · rw [evalMat_r0 R .iotaRX rfl (succIotaRX R) rfl]; unfold succIotaRX
            simp [evalMat_add, evalMat_single, map_neg, MulOpposite.unop_neg, P1ZeroDiffRaw.action_mul,
              graphRaw_act_cR_zero, sInc0, gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_self, graphAct10]
          · rw [evalMat_r0 R .iotaRY rfl (succIotaRY R) rfl]; unfold succIotaRY
            simp only [evalMat_add, evalMat_single, reduceCtorEq, ↓reduceIte, Pi.add_apply, Prod.fst_add,
              Prod.fst_zero, Pi.zero_apply, add_zero, zero_add, hinc_p0r, map_zero,
              P1ZeroDiffRaw.projV_apply_self, map_add, map_neg, MulOpposite.unop_add, MulOpposite.unop_neg,
              P1ZeroDiffRaw.action_mul, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply,
              graphRaw_act_cR_zero, graphRaw_act_iotaRX_zero, LinearMap.zero_apply,
              row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, rawAt_elim0 (n := m + 2) R 0 rfl,
              aiotaRY, ac, (graphRaw R (m + 2)).action_pA false, rawAt_labelEnd_eq,
              P1Label.src, P1Label.tgt, P1Label.deg, ↓reduceDIte, Int.reduceNeg, Int.reduceEq,
              gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_self, graphAct10, LinearMap.zero_apply]
            rcases m with _ | m' <;> fin_cases c <;> simp [rawAt_projV, rawAt, graphAct10, graphAct00, mkLM, r1Dim0_3]
        rcases m with _ | m' <;> exact hrc ⟨j.1, j.2⟩
    · dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun, gm_zero, Prod.snd_zero, Pi.zero_apply]
      rcases n with _ | _ | _ | m' <;> first | exact Fin.elim0 j | simp [hr1q]
  · fin_cases v <;> try exact (hv rfl).elim
    all_goals ext j <;> dsimp only [sProj, LinearMap.coe_mk, AddHom.coe_mk, sProjFun, gm_zero,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply] <;> try exact Fin.elim0 j
    · rcases n with _ | _ | m <;> dsimp only <;>
        first | exact Fin.elim0 j | (simp [hcut .p0r (by decide)]; done) |
          (split_ifs <;> first | exact congrFun (hcut1 .p0x (by decide)) _ | exact congrFun (hcut1 .p0y (by decide)) _)
    · rcases n with _ | _ <;> first | exact Fin.elim0 j | simp [hcut .p1 (by decide)]
    · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | simp [hcut1 .p1 (by decide)]
    · rcases n with _ | _ | _ <;> dsimp only <;> (try split_ifs) <;>
        first | exact congrFun (hcut (.r0a 0) (by decide)) _ |
          exact congrFun (hcut (.r0c _) (by simp [SuccIdx.vert])) _
    · rcases n with _ | _ | _ <;> first | exact Fin.elim0 j | simp [hcut .r0q (by decide)]
    · simp [hcut .e (by decide)]
    · simp [hcut .h (by decide)]
    · simp [hcut .q0 (by decide)]
    · simp [hcut .q1x (by decide), hcut .q1y (by decide)]

private lemma sPt0_r1b2_srAct_dot3_bq0 {n : ℕ} (c : R) :
    srAct R (dot3 (withPin := false) R (ab R) (at_ R) (aq0 R)) (sPt0 (n := n) R (.r1b 2) (fun _ ↦ c)) =
      sPt0 (n := n) R .q0 (fun j ↦ if j.1 = n + 3 then -c else 0) := by
  have hk : ∀ k : Fin 3, srAct R (ab R k * at_ R * aq0 R k) (sPt0 R (.r1b 2) (fun _ ↦ c)) =
      if k = 2 then sPt0 R .q0 (fun j ↦ if j.1 = n + 3 then -c else 0) else 0 := fun k ↦ by
    rw [srAct_mul, srAct_mul, show ab R k = pA R (.abv (1 : Fin 2).castSucc k) rfl from rfl,
      sPt0_r1_srAct_ab]
    fin_cases k
    · simp [srAct_zero_right]
    · simp [srAct_zero_right]
    · simp only [Fin.isValue, Fin.reduceFinMk, ↓reduceDIte, ↓reduceIte]
      have ht : srAct R (at_ R) (sPt0 (n := n) R .e (fun _ ↦ c)) = sPt0 R .h (fun _ ↦ c) := by
        refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
        · rw [evalMat_r0 R .t rfl (succT R) rfl]; unfold succT
          rw [evalMat_single_sPt0, dite_eq_left rfl, r0_sPt0]; split_ifs with hi
          · subst hi; rw [at_, (graphRaw R n).action_pA false, rawAt_labelEnd_deg0 R .t rfl, rawAt_projV]
            funext j; simp [rawAt, graphAct00]
          · rfl
        · rw [evalMat_r1 R .t rfl (succT R) rfl]; unfold succT
          rw [evalMat_single_sPt0, dite_eq_left rfl, r1_sPt0]; split_ifs with hi
          · subst hi; funext j; exact Fin.elim0 j
          · rfl
      rw [ht]; refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
      · rw [evalMat_r0 R (.q 0 2) rfl (succQ0 R 2) rfl]; unfold succQ0
        rw [evalMat_single_sPt0, dite_eq_left rfl, r0_sPt0]; split_ifs with hi
        · subst hi; rw [P1ZeroDiffRaw.action_mul, LinearMap.comp_apply, aq0, yQ,
            (graphRaw R n).action_pA false, (graphRaw R n).action_pA false,
            rawAt_labelEnd_deg0 R (.q 0 2) rfl, rawAt_labelEnd_deg0 R (.kron 2 false) rfl, rawAt_projV]
          funext j; simp only [rawAt, ↓reduceDIte, graphAct00, polyMulY, mkLM, LinearMap.coe_mk,
            AddHom.coe_mk, Fin.val_two]
          by_cases h0 : j.1 = 0 <;> by_cases h3 : j.1 = n + 3
          all_goals simp only [h0, h3, Fin.lt_def, Fin.val_zero, ↓reduceIte]
          all_goals split_ifs <;> first | omega | contradiction | rfl
        · rfl
      · rw [evalMat_r1 R (.q 0 2) rfl (succQ0 R 2) rfl]; unfold succQ0
        rw [evalMat_single_sPt0, dite_eq_left rfl, r1_sPt0]; split_ifs with hi
        · subst hi; funext j; exact Fin.elim0 j
        · rfl
  unfold dot3; rw [srAct_add_left, srAct_add_left, hk 0, hk 1, hk 2]; simp

set_option maxHeartbeats 800000 in
/-- `aVal g0` vanishes on `rel7_1` evaluated on `X^1`. -/
private lemma aVal_g0_rel7_1 {n : ℕ} {x : (graphMod R false (n + 1)).M}
    (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
      (pA (withPin := false) R .rel7_1 rfl) x = 0 := by
  rcases n with _ | _ | m
  · rw [← aVal_g0_cutIn R .rel7_1 rfl x]
    have : gmAct R (eP1 R 1) x = 0 := funext fun w ↦ by
      rw [gmAct_idem]; split_ifs with hw
      · subst hw; exact Prod.ext (hx 1) (funext fun j ↦ Fin.elim0 j)
      · rfl
    change aVal _ _ _ _ _ (gmAct R (eP1 R 1) x) = 0; rw [this, map_zero]
  · rw [← aVal_g0_cutIn R .rel7_1 rfl x]
    have : gmAct R (eP1 R 1) x = 0 := funext fun w ↦ by
      rw [gmAct_idem]; split_ifs with hw
      · subst hw; exact Prod.ext (hx 1) (funext fun j ↦ Fin.elim0 j)
      · rfl
    change aVal _ _ _ _ _ (gmAct R (eP1 R 1) x) = 0; rw [this, map_zero]
  · rw [aVal_g0_pA_neg1 R .rel7_1 rfl rfl hx]
    have hp := aVal_F0_pa_pb_deg1 R x hx
    have hq1 : ∀ (p : pathAlgebra R (P1V false)) (k : Fin 3),
        p ∈ gradeBy R (p1DiagDeg (withPin := false)) 0 →
        aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (F0 R (m + 2)) p x = 0 →
        aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (F0 R (m + 2))
          (p * ag R * aq1 R k) x = 0 := fun p k hpd hp0 ↦ by
      have hpx := gmAct_mem1 R hpd hx
      rw [aVal_F0_mul, aVal_F0_mul, gmAct_mul, hp0, srAct_zero_right, add_zero,
        aVal_F0_pA_deg1 R .g rfl hpx, aVal_F0_pA_deg1 R (.q 1 k) rfl (gmAct_pA_mem1 R .g rfl rfl hpx)]
      simp [srAct_zero_right]
    have hf : aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (F0 R (m + 2))
        (p1LabelBoundary R .rel7_1) x = 0 := by
      dsimp only [p1LabelBoundary]
      rw [aVal_F0_add, aVal_F0_mul, aVal_F0_pA_deg1 R .iota1 rfl hx,
        aVal_F0_dot3_bq0_deg1 R (gmAct_pA_mem1 R .iota1 rfl rfl hx), srAct_zero_right, add_zero,
        zero_add, aVal_F0_add, aVal_F0_sub,
        hq1 _ 0 (c0_pb0 R).spec.deg hp.2.2.1,
        hq1 _ 1 (HasSpec.ofLabel R (.mn 1) rfl).deg (by
          change aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (F0 R (m + 2)) (pA R (.mn 1) rfl) x = 0
          rw [aVal_F0_pA_deg1 R (.mn 1) rfl hx]),
        hq1 _ 2 (c0_pb1 R).spec.deg hp.2.2.2, sub_self, add_zero]
    rw [hf, sub_zero, sub_eq_zero]
    have hcut : ∀ v : Fin 8, v ≠ 6 → gmAct R (pA (withPin := false) R .rel7_1 rfl) x v = 0 :=
      fun v hv ↦ by rw [gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_ne hv]
    refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [evalMat_r0 R .rel7_1 rfl (succRel7_1 R) rfl, r0_sInc]; unfold succRel7_1
      rw [evalMat_single]; by_cases hi : i = .q0
      · subst hi; rw [ite_eq_left rfl, row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1,
          rawAt_elim0 (n := m + 2) R 0 rfl, gmAct_pA, P1ZeroDiffRaw.projV_apply_self]
        unfold r7_1Ent tele3 dot3
        simp only [map_add, map_sub, MulOpposite.unop_add, MulOpposite.unop_sub,
          P1ZeroDiffRaw.action_mul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          aq0R, graphRaw_act_qR_zero, LinearMap.zero_apply, map_zero, add_zero, sub_zero]
        rw [graphRaw_act_abvR1_ne3 R (m + 2) 0 (by decide),
          graphRaw_act_abvR1_ne3 R (m + 2) 1 (by decide),
          graphRaw_act_abvR1_ne3 R (m + 2) 2 (by decide)]
        simp only [LinearMap.zero_apply, map_zero, add_zero, sub_zero, zero_sub, LinearMap.neg_apply, neg_neg]
        have har7 : ((graphRaw R (m + 2)).action false (ar7_1 (withPin := false) R)).unop =
            (graphRaw R (m + 2)).labelEnd .rel7_1 := (graphRaw R (m + 2)).action_pA false .rel7_1 rfl
        simp only [yP, xQ, yQ, aiota00, aiotaR0, aiotaRY, ab, abR, at_, aq0, ar7_1,
          (graphRaw R (m + 2)).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt,
          P1Label.deg, ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero]
        funext j; dsimp only [sInc0]
        rw [(graphRaw R (m + 3)).labelEnd_apply_self, dite_eq_right (by decide),
          dite_eq_left (rfl : P1Label.rel7_1.deg = -1)]
        rcases m with _ | m'
        · fin_cases j <;> simp [rawAt, graphAct00, graphAct11, graphAct10, mkLM, polyMulX, polyMulY]
        · simp only [rawAt, ↓reduceDIte, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.fst_sub,
            Prod.fst_zero, Pi.zero_apply, add_zero, sub_zero, graphAct00, graphAct11, graphAct10,
            dualMulY, polyMulX, polyMulY, mkLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
            Fin.val_succ, Fin.val_two, Fin.val_mk, ↓reduceIte]
          by_cases h1 : 4 ≤ j.1 ∧ j.1 ≤ m' + 5 ∧ j.1 % 2 = 0 <;>
            by_cases h2 : j.1 = m' + 6 <;> by_cases h3 : m' % 2 = 0
          all_goals simp [h1, h2, h3, rawAt, SuccIdx.base, P1Label.tgt]
          all_goals first | omega |
            (exact congrArg ((x 1).2) (Fin.ext (by dsimp only; omega))) |
            (split_ifs <;> first | omega |
              (try simp only [Fin.lt_def, Fin.val_zero] at *; omega) |
              (exact congrArg ((x 1).2) (Fin.ext (by dsimp only; omega))) |
              (simp; done))
          all_goals (have hfn : ∀ {a b : Fin (m' + 2)}, a.1 = b.1 → (x 1).2 a = (x 1).2 b :=
            fun h ↦ congrArg (x 1).2 (Fin.ext h); exact hfn (by dsimp only; omega))
      · rw [ite_eq_right hi]; funext j; cases i <;> try exact (hi rfl).elim
        all_goals rcases m with _ | _ <;> simp [sInc0, hcut 0 (by decide), hcut 1 (by decide),
          hcut 2 (by decide), hcut 3 (by decide), hcut 4 (by decide), hcut 5 (by decide), hcut 7 (by decide)]
        all_goals try exact Fin.elim0 j
    · rw [evalMat_r1 R .rel7_1 rfl (succRel7_1 R) rfl, r1_sInc]; unfold succRel7_1
      rw [evalMat_single]; by_cases hi : i = .q0
      · subst hi; funext j; exact Fin.elim0 j
      · rw [ite_eq_right hi]; funext j; cases i <;> try exact (hi rfl).elim
        all_goals simp [sInc1, hcut 0 (by decide), hcut 1 (by decide)]

set_option maxHeartbeats 800000 in
/-- `aVal g0` vanishes on `rel7_0` evaluated on `X^1`. -/
private lemma aVal_g0_rel7_0 {n : ℕ} {x : (graphMod R false (n + 1)).M}
    (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
      (pA (withPin := false) R .rel7_0 rfl) x = 0 := by
  have hcut : ∀ v : Fin 8, v ≠ 6 → gmAct R (pA (withPin := false) R .rel7_0 rfl) x v = 0 :=
    fun v hv ↦ by rw [gmAct_pA, (graphRaw R (n + 1)).labelEnd_apply_ne hv]
  have hkill_ne : ∀ (i : SuccIdx), i ≠ .q0 →
      r0 (sInc R n (gmAct R (pA (withPin := false) R .rel7_0 rfl) x)) i = 0 := fun i hi ↦ by
    rw [r0_sInc]; funext j; cases i <;> try exact (hi rfl).elim
    all_goals rcases n with _ | _ | _ | _ <;> simp [sInc0, hcut 0 (by decide), hcut 1 (by decide),
      hcut 2 (by decide), hcut 3 (by decide), hcut 4 (by decide), hcut 5 (by decide), hcut 7 (by decide)]
    all_goals first | exact Fin.elim0 j | rfl | (split_ifs <;> rfl)
  have hkill_ne1 : ∀ (i : SuccIdx),
      r1 (sInc R n (gmAct R (pA (withPin := false) R .rel7_0 rfl) x)) i = 0 := fun i ↦ by
    rw [r1_sInc]; funext j; cases i <;>
      rcases n with _ | _ | _ <;> simp [sInc1, hcut 0 (by decide), hcut 1 (by decide)] <;>
      first | exact Fin.elim0 j | rfl | (split_ifs <;> rfl)
  rw [aVal_g0_pA_neg1 R .rel7_0 rfl rfl hx]
  have hpb0 : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
      (xP R * pb0 R * ag R * aq1 R 1) x = 0 := by
    have hpx := gmAct_pA_mem1 R (.kron 0 true) rfl rfl hx
    have hp := aVal_F0_pa_pb_deg1 R _ hpx
    have hpb := gmAct_mem1 R (c0_pb0 R).spec.deg hpx
    rw [aVal_F0_mul, aVal_F0_mul, aVal_F0_mul, gmAct_mul, gmAct_mul,
      aVal_F0_pA_deg1 R (.kron 0 true) rfl hx, hp.2.2.1, aVal_F0_pA_deg1 R .g rfl hpb,
      aVal_F0_pA_deg1 R (.q 1 1) rfl (gmAct_pA_mem1 R .g rfl rfl hpb)]
    rcases n with _ | _ | m <;> simp [srAct_zero_right]
  have hfd : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n)
      (p1LabelBoundary R .rel7_0) x =
      match n with
      | 0 | 1 => 0
      | m + 2 => sPt0 (n := m + 2) R .q0 (fun j ↦
          if j.1 = m + 5 then -(gmAct R (aiota00 R) x 2).2 ⟨m, by simp [graphDim1]⟩ else 0) := by
    dsimp only [p1LabelBoundary]
    rw [aVal_F0_add, hpb0, add_zero, aVal_F0_mul, aVal_F0_mul, gmAct_mul,
      aVal_F0_dot3_bq0_deg1 R (gmAct_pA_mem1 R (.kron 1 true) rfl rfl (gmAct_pA_mem1 R .iota00 rfl rfl hx)),
      zero_add, aVal_F0_pA_deg1 R .iota00 rfl hx,
      aVal_F0_pA_deg1 R (.kron 1 true) rfl (gmAct_pA_mem1 R .iota00 rfl rfl hx)]
    rcases n with _ | _ | m
    · simp [srAct_zero_right]
    · simp only [zero_add]
      have hxrc : srAct R (xR (withPin := false) R) (sPt0 (n := 1) R (.r0c 0) (fun _ ↦ -(x 0).2 0)) =
          sPt0 (n := 1) R (.r1c 0) (fun _ ↦ -(x 0).2 0) :=
        row_ext R (fun i ↦ by rw [show xR R = pA R (.kron 1 true) rfl from rfl, sPt0_r0c_srAct_k1, r0_sPt0]; simp)
          (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
      rw [hxrc]; unfold dot3
      have h0 : ∀ k : Fin 3, srAct R (ab (withPin := false) R k) (sPt0 (n := 1) R (.r1c 0) (fun _ ↦ -(x 0).2 0)) = 0 :=
        fun k ↦ by rw [show ab R k = pA R (.abv (1 : Fin 2).castSucc k) rfl from rfl, sPt0_r1_srAct_ab]; simp
      rw [srAct_add_left, srAct_add_left, srAct_mul, srAct_mul, srAct_mul, srAct_mul, srAct_mul, srAct_mul,
        h0 0, h0 1, h0 2]
      simp only [srAct_zero_right, add_zero]
    · simp only [srAct_zero_right, add_zero]
      exact sPt0_r1b2_srAct_dot3_bq0 R _
  rw [hfd]
  rcases n with _ | _ | m
  · have hx0 : x = 0 := funext fun w ↦ Prod.ext (hx w) (funext fun j ↦ by fin_cases w <;> exact Fin.elim0 j)
    subst hx0
    have hg0 : gmAct R (pA (withPin := false) R .rel7_0 rfl) (0 : (graphMod R false 1).M) = 0 := map_zero _
    rw [hg0, map_zero, srAct_zero_right, sub_zero, sub_zero]
  · simp only [sub_zero, sub_eq_zero]
    refine row_ext R (fun i ↦ ?_) (fun i ↦ funext fun j ↦ by cases i <;> exact Fin.elim0 j)
    rw [evalMat_r0 R .rel7_0 rfl (succRel7_0 R) rfl]; unfold succRel7_0
    by_cases hi : i = .q0
    · subst hi; rw [r0_sInc]
      simp only [evalMat_add, evalMat_single, ↓reduceIte, Pi.add_apply, Prod.fst_add,
        P1ZeroDiffRaw.projV_apply_self, row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1,
        rawAt_elim0 (n := 1) R 0 rfl, rawAt_elim1 (n := 1) R 0 rfl, rawAt_elim1 (n := 1) R 1 rfl,
        rawAt_zero (n := 1) R 0, map_zero, Prod.fst_zero, Pi.zero_apply, add_zero]
      unfold r7_0R pb0
      simp only [map_add, MulOpposite.unop_add, P1ZeroDiffRaw.action_mul, LinearMap.add_apply,
        LinearMap.comp_apply, aiota1, ah1, xR, ab, at_, ag, aq0, aq1, xQ, yQ,
        (graphRaw R 1).action_pA false, rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg,
        ↓reduceDIte, Int.reduceNeg, Int.reduceEq, Fin.reduceEq, map_zero]
      funext j; rw [gmAct_pA, (graphRaw R 2).labelEnd_apply_self, dite_eq_right (by decide),
        dite_eq_left (rfl : P1Label.rel7_0.deg = -1)]
      fin_cases j <;> simp [rawAt, graphAct00, graphAct10, mkLM, polyMulX, polyMulY]
    · rw [hkill_ne i hi]; simp [evalMat_add, evalMat_single, hi]
  · refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
    · rw [r0_sub, r0_sub, r0_zero, evalMat_r0 R .rel7_0 rfl (succRel7_0 R) rfl, r0_sPt0]
      unfold succRel7_0
      by_cases hi : i = .q0
      · subst hi; rw [dite_eq_left rfl, r0_sInc]
        have hinc_p0r : TwistRow.ent (p1SuccDataU R false) (graphLocU R false (m + 2))
            (sInc R (m + 2) x) .p0r = 0 := by
          rw [row_ent_eq_rawAt, r0_sInc, r1_sInc]; exact rawAt_zero (n := m + 2) R 1
        simp only [evalMat_add, evalMat_single, ↓reduceIte, hinc_p0r, map_zero, zero_add,
          Pi.add_apply, Prod.fst_add, P1ZeroDiffRaw.projV_apply_self]
        simp only [row_ent_eq_rawAt, r0_sInc, r1_sInc, sInc0, sInc1, rawAt_elim0 (n := m + 2) R 0 rfl,
          rawAt_zero (n := m + 2) R 1, map_zero, Prod.fst_zero, Pi.zero_apply, zero_add, add_zero]
        unfold r7_0X r7_0Y tele3 dot3
        simp only [map_add, map_sub, MulOpposite.unop_add, MulOpposite.unop_sub,
          P1ZeroDiffRaw.action_mul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
          aq0R, graphRaw_act_qR_zero, graphRaw_act_iotaRX_zero, LinearMap.zero_apply, map_zero,
          add_zero, sub_zero]
        rw [graphRaw_act_abvR1_ne3 R (m + 2) 0 (by decide),
          graphRaw_act_abvR1_ne3 R (m + 2) 1 (by decide),
          graphRaw_act_abvR1_ne3 R (m + 2) 2 (by decide)]
        simp only [LinearMap.zero_apply, map_zero, add_zero, sub_zero, zero_sub, LinearMap.neg_apply,
          neg_neg, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.fst_sub, sub_self,
          aiotaRY, aiotaR0, ar7_0, ab, at_, aq0, xQ, yQ, (graphRaw R (m + 2)).action_pA false,
          rawAt_labelEnd_eq, P1Label.src, P1Label.tgt, P1Label.deg, ↓reduceDIte, Int.reduceNeg,
          Int.reduceEq, Fin.reduceEq]
        funext j
        rw [gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_self, dite_eq_right (by decide),
          dite_eq_left (rfl : P1Label.rel7_0.deg = -1), gmAct_pA, (graphRaw R (m + 3)).labelEnd_apply_self,
          dite_eq_left (rfl : P1Label.iota00.deg = 0)]
        rcases m with _ | m'
        · simp only [show rawAt (n := 2) R SuccIdx.p0r.base 0 ![] = 0 from by
              rw [Subsingleton.elim (![] : Fin 0 → R) 0]; exact rawAt_zero (n := 2) R 1,
            map_zero, Prod.fst_zero, Pi.zero_apply, zero_add, add_zero]
          fin_cases j <;> simp [rawAt, SuccIdx.base, graphAct00, graphAct11, graphAct10, mkLM, polyMulX, polyMulY]
        · simp only [show rawAt (n := m' + 3) R SuccIdx.p0r.base 0 0 = 0 from rawAt_zero (n := m' + 3) R 1,
            map_zero, rawAt, SuccIdx.base, ↓reduceDIte, Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.fst_sub,
            Prod.fst_zero, Pi.zero_apply, add_zero, sub_zero, graphAct00, graphAct11, graphAct10,
            polyMulX, mkLM, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
            Fin.val_succ, Fin.val_mk, P1Label.tgt]
          by_cases h1 : 3 ≤ j.1 ∧ j.1 ≤ m' + 5 ∧ j.1 % 2 = 1 <;>
            by_cases h2 : j.1 = m' + 6 <;> by_cases h3 : (m' + 1) % 2 = 0
          all_goals simp [h1, h2, h3, rawAt, SuccIdx.base, P1Label.tgt]
          all_goals first | omega | (split_ifs <;> first | omega | simp |
            (rw [sub_eq_zero]; exact congrArg ((x 0).2) (Fin.ext (by simp; omega))) |
            (rw [neg_add_eq_zero]; exact congrArg ((x 0).2) (Fin.ext (by simp; omega))) | ring)
      · rw [dite_eq_right hi, hkill_ne i hi]; simp [evalMat_add, evalMat_single, hi]
    · rw [r1_sub, r1_sub, r1_zero, evalMat_r1 R .rel7_0 rfl (succRel7_0 R) rfl, r1_sPt0, hkill_ne1 i]
      unfold succRel7_0; simp only [evalMat_add, evalMat_single, sub_zero]
      by_cases hi : i = .q0
      · subst hi; funext j; exact Fin.elim0 j
      · simp [hi]

/-! #### Cancellation of `abvR 2`, `rel3`, and `rel6` via `qNu` -/

private def rawAt1LM (n : ℕ) (v : Fin 8) :
    (Fin (graphDim1 n v) → R) →ₗ[R] (graphMod R false n).M where
  toFun f := rawAt R v 0 f
  map_add' a b := funext fun w ↦ by
    by_cases hw : w = v
    · subst hw; simp [rawAt, gm_add]
    · simp [rawAt, hw, gm_add]
  map_smul' c a := funext fun w ↦ by
    by_cases hw : w = v
    · subst hw; simp [rawAt, gm_smul]
    · simp [rawAt, hw, gm_smul]

private lemma rawAt1LM_mem1 (n : ℕ) (v : Fin 8) (f : Fin (graphDim1 n v) → R) :
    rawAt1LM R n v f ∈ (graphMod R false n).grading 1 := fun w ↦ by
  by_cases hw : w = v
  · subst hw; simp [rawAt1LM, rawAt]
  · simp [rawAt1LM, rawAt, hw]

private def proj1LM (n : ℕ) (v : Fin 8) :
    (graphMod R false n).M →ₗ[R] (Fin (graphDim1 n v) → R) where
  toFun x := (x v).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def qNuTerm (n : ℕ) (k : Fin 3) :
    (graphMod R false (n + 1)).M →ₗ[R] (succRow R false n).M :=
  match n with
  | m' + 3 =>
    let lift : (Fin (m' + 1) → R) →ₗ[R] (Fin (m' + 2) → R) := polyMulX R (m' + 1)
    match k with
    | 0 => (aVal (p1F R) (graphMod R false (m' + 4)) (succRow R false (m' + 3)) (g0 R (m' + 3))
        (ar3 R 0)).comp ((rawAt1LM R (m' + 4) 1).comp (lift.comp (proj1LM R (m' + 4) 3)))
    | 1 => (aVal (p1F R) (graphMod R false (m' + 4)) (succRow R false (m' + 3)) (g0 R (m' + 3))
        (ar3 R 1)).comp ((rawAt1LM R (m' + 4) 1).comp (lift.comp (proj1LM R (m' + 4) 3)))
    | 2 => (aVal (p1F R) (graphMod R false (m' + 4)) (succRow R false (m' + 3)) (g0 R (m' + 3))
        (avR R 3)).comp ((rawAt1LM R (m' + 4) 2).comp (lift.comp (proj1LM R (m' + 4) 3)))
  | _ => 0

set_option maxHeartbeats 800000 in
private lemma qNuTerm_mem (n : ℕ) (k : Fin 3) (m : ℤ) (x : (graphMod R false (n + 1)).M)
    (hx : x ∈ (graphMod R false (n + 1)).grading m) :
    qNuTerm R n k x ∈ (succRow R false n).grading (m + (0 + (0 - 1))) := by
  by_cases hm : m = 1
  · subst hm; rcases n with _ | _ | _ | m'
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · fin_cases k
      · exact aVal_g0_pA_mem (n := m' + 3) R (.rel3 0) rfl (rawAt1LM_mem1 R (m' + 4) 1 _)
      · exact aVal_g0_pA_mem (n := m' + 3) R (.rel3 1) rfl (rawAt1LM_mem1 R (m' + 4) 1 _)
      · exact aVal_g0_pA_mem (n := m' + 3) R (.abvR 2 3) rfl (rawAt1LM_mem1 R (m' + 4) 2 _)
  · have hz : proj1LM R (n + 1) 3 x = 0 := by
      by_cases h0 : m = 0
      · subst h0; exact hx 3
      · rw [graphMod_eq_zero_of_ne R h0 hm hx]; rfl
    rcases n with _ | _ | _ | m'
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · exact Submodule.zero_mem _
    · fin_cases k <;> (dsimp only [qNuTerm, LinearMap.comp_apply, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceFinMk]; rw [hz, map_zero, map_zero, map_zero]; exact Submodule.zero_mem _)

set_option maxHeartbeats 800000 in
private lemma qNuTerm_cut (n : ℕ) (k : Fin 3) (x : (graphMod R false (n + 1)).M) :
    srAct R (eP1 (withPin := false) R 4) (qNuTerm R n k x) = qNuTerm R n k x := by
  rcases n with _ | _ | _ | m'
  · exact srAct_zero_right R _
  · exact srAct_zero_right R _
  · exact srAct_zero_right R _
  · fin_cases k
    · dsimp only [qNuTerm, LinearMap.comp_apply, Fin.isValue, Fin.zero_eta]
      exact aVal_g0_cut R (.rel3 0) rfl _
    · dsimp only [qNuTerm, LinearMap.comp_apply, Fin.isValue, Fin.mk_one]
      exact aVal_g0_cut R (.rel3 1) rfl _
    · dsimp only [qNuTerm, LinearMap.comp_apply, Fin.isValue, Fin.reduceFinMk]
      exact aVal_g0_cut R (.abvR 2 3) rfl _

private lemma qNuTerm_d (n : ℕ) (k : Fin 3) (x : (graphMod R false (n + 1)).M) :
    (succRow R false n).d (qNuTerm R n k x) = 0 := by
  have h4 : ∀ i : SuccIdx, i.vert ≠ 4 → r0 (qNuTerm R n k x) i = 0 ∧ r1 (qNuTerm R n k x) i = 0 :=
    fun i hi ↦ by
      rw [← qNuTerm_cut R n k x]
      exact ⟨by rw [succRow_r0_idem, ite_eq_right hi], by rw [succRow_r1_idem, ite_eq_right hi]⟩
  rw [succRow_d_eq]
  refine row_ext R (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [r0_mkRow, r0_zero]; cases i with
    | p0r => rcases n with _ | _ <;> (funext j; simp [sD0, (h4 .p0x (by decide)).1, (h4 .p0y (by decide)).1])
    | r0q => funext j; simp [sD0, (h4 (.r0a 0) (by decide)).1, (h4 (.r0a 1) (by decide)).1,
        (h4 (.r0b 0) (by decide)).1, (h4 (.r0b 1) (by decide)).1]
    | r1q => funext j; simp [sD0, (h4 (.r1a 0) (by decide)).1, (h4 (.r1a 1) (by decide)).1,
        (h4 (.r1a 2) (by decide)).1, (h4 (.r1b 0) (by decide)).1, (h4 (.r1b 1) (by decide)).1,
        (h4 (.r1b 2) (by decide)).1]
    | q1x | q1y => simp [sD0, (h4 .q1r (by decide)).1]
    | _ => rfl
  · rw [r1_mkRow, r1_zero]; cases i with
    | p0r => rcases n with _ | _ | m <;> (funext j; simp [sD1, (h4 .p0x (by decide)).2, (h4 .p0y (by decide)).2])
    | _ => rfl

private def qA (n : ℕ) :
    (Σ i j : Fin 8, @Quiver.Hom (Fin 8) (p1DiagQuiver false) i j) →
      (graphMod R false (n + 1)).M →ₗ[R] (succRow R false n).M
  | ⟨_, _, ⟨.abv 2 k, _, _, _⟩⟩ => qNuTerm R n k
  | _ => 0

private def QNu (n : ℕ) : DiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) 0 :=
  mkDiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) 0 0 (qA R n)
    (fun _ _ _ ↦ Submodule.zero_mem _)
    (fun b m x hx ↦ by
      rcases b with ⟨i, j, ⟨l, hl, hs, ht⟩⟩
      cases l with
      | abv w k =>
        fin_cases w
        · exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
        · exact qNuTerm_mem R n k m x hx
      | _ => exact Submodule.zero_mem _)

private lemma vVal_QNu (n : ℕ) (x : (graphMod R false (n + 1)).M) :
    vVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) x = 0 :=
  vVal_mkDiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) 0 _ _ _ _
    (fun _ _ ↦ (srAct_zero_right R _).symm) x

private lemma aVal_QNu_pA {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n)
        (pA (withPin := false) R l hl) x =
      match l with
      | .abv 2 k => qNuTerm R n k x
      | _ => 0 := by
  conv_lhs => rw [QNu, pA, aVal_mkDiagHom]
  cases l with
  | abv w k =>
    fin_cases w
    · dsimp only [Fin.isValue, Fin.zero_eta, qA, mkA, P1V.of]; exact srAct_zero_right R _
    · dsimp only [Fin.isValue, Fin.mk_one, qA, mkA, P1V.of]; exact srAct_zero_right R _
    · dsimp only [Fin.isValue, Fin.reduceFinMk, qA, mkA, P1V.of]
      change srAct R (eP1 R 4) (qNuTerm R n k (gmAct R (eP1 R 3) x)) = qNuTerm R n k x
      rw [qNuTerm_cut]
      have h3 : proj1LM R (n + 1) 3 (gmAct R (eP1 R 3) x) = proj1LM R (n + 1) 3 x := by
        dsimp only [proj1LM, LinearMap.coe_mk, AddHom.coe_mk]; rw [gmAct_idem]; simp
      rcases n with _ | _ | _ | m'
      · rfl
      · rfl
      · rfl
      · fin_cases k <;> (dsimp only [qNuTerm, LinearMap.comp_apply, Fin.isValue, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk]; rw [h3])
  | _ => dsimp only [qA, mkA, P1V.of]; exact srAct_zero_right R _

private lemma aVal_QNu_mul {n : ℕ} (a b : pathAlgebra R (P1V false)) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) (a * b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) b (gmAct R a x) +
        srAct R b (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) a x) :=
  aVal_mul (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) a b x

private lemma aVal_QNu_sub {n : ℕ} (a b : pathAlgebra R (P1V false)) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) (a - b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) a x -
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) b x :=
  aVal_sub (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) a b x

private lemma aVal_QNu_add {n : ℕ} (a b : pathAlgebra R (P1V false)) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) (a + b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) a x +
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) b x :=
  aVal_add (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) a b x

private lemma aVal_QNu_neg {n : ℕ} (a : pathAlgebra R (P1V false)) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) (-a) x =
      -aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) a x :=
  aVal_neg (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) a x

private def fAF (n : ℕ) (b : Σ i j : Fin 8, @Quiver.Hom (Fin 8) (p1DiagQuiver false) i j) :
    (graphMod R false (n + 1)).M →ₗ[R] (succRow R false n).M :=
  fA0 R n b + qA R n b

private def FF (n : ℕ) : DiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) 0 :=
  mkDiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) 0 (sInc R n) (fAF R n)
    (fun m x hx ↦ by
      have h := sInc_mem R n m x hx; rw [add_zero]
      exact fun i ↦ h i)
    (fun b m x hx ↦ Submodule.add_mem _ (fA0_hasDeg R n b m x hx) (by
      rcases b with ⟨i, j, ⟨l, hl, hs, ht⟩⟩
      cases l with
      | abv w k =>
        fin_cases w
        · exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
        · exact qNuTerm_mem R n k m x hx
      | _ => exact Submodule.zero_mem _))

private lemma vVal_FF (n : ℕ) (x : (graphMod R false (n + 1)).M) :
    vVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (FF R n) x = sInc R n x :=
  vVal_mkDiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) 0 _ _ _ _
    (fun i y ↦ sInc_idem R n i y) x

private lemma aVal_FF_eq_add (n : ℕ) (a : (p1Alg R false).A) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (FF R n) a x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (F0 R n) a x +
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n) a x := by
  have heq : FF R n = F0 R n + QNu R n := diagHom_ext (p1F R) (graphMod R false (n + 1)) (succRow R false n)
    (LinearMap.ext fun y ↦ by
      rw [vVal_FF]; change sInc R n y = vVal _ _ _ (F0 R n) y + vVal _ _ _ (QNu R n) y
      rw [vVal_F0, vVal_QNu, add_zero])
    (fun i j e ↦ LinearMap.ext fun y ↦ by
      rcases e with ⟨l, hl, rfl, rfl⟩
      have hl' : l.isPin = false := hl.resolve_left (by decide)
      change aVal _ _ _ (FF R n) (ofArrow ⟨l, hl, rfl, rfl⟩) y =
        aVal _ _ _ (F0 R n) (ofArrow ⟨l, hl, rfl, rfl⟩) y +
          aVal _ _ _ (QNu R n) (ofArrow ⟨l, hl, rfl, rfl⟩) y
      rw [FF, F0, QNu, aVal_mkDiagHom, aVal_mkDiagHom, aVal_mkDiagHom, fAF, LinearMap.add_apply]
      exact srAct_add_right R _ _ _)
  rw [heq]; rfl

private def gF (n : ℕ) : DiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) (0 + 1) :=
  homogeneousMapDifferential (p1F R).algebra (FF R n)

private lemma aVal_gF_pA_mem {n : ℕ} {m : ℤ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading m) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      (pA (withPin := false) R l hl) x ∈ (succRow R false n).grading (m + l.deg) := by
  have h := aVal_ofArrow_hasDeg (p1F R) (graphMod R false (n + 1)) (succRow R false n)
    (gF R n) ⟨l, Or.inr hl, rfl, rfl⟩ m x hx
  rwa [show (p1F R).degree ⟨l, Or.inr hl, rfl, rfl⟩ + (0 + 1 - 1) = l.deg by
    change l.deg + (0 + 1 - 1) = l.deg; omega] at h

private lemma aVal_gF_eq_sub_QNu {n : ℕ} {m : ℤ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading m) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
        (pA (withPin := false) R l hl) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n)
          (pA (withPin := false) R l hl) x +
        m.negOnePow • aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n)
          (p1LabelBoundary R l) x := by
  have hF := aVal_d' (p1F R) (graphMod R false (n + 1)) (succRow R false n) rfl (FF R n)
    (pA (withPin := false) R l hl) hx
  rw [vVal_FF, vVal_FF, show DifferentialGraded.gradedSign R 0 = 1 by simp [DifferentialGraded.gradedSign],
    one_smul, show (p1F R).algebra.d (pA R l hl) = p1LabelBoundary R l from p1Alg_d_pA R l hl,
    aVal_FF_eq_add, aVal_FF_eq_add, map_add, smul_add] at hF
  have hdQ : (succRow R false n).d (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n)
      (QNu R n) (pA R l hl) x) = 0 := by
    rw [aVal_QNu_pA]; cases l with
    | abv w k => fin_cases w <;> first | exact map_zero _ | exact qNuTerm_d R n k x
    | _ => exact map_zero _
  rw [hdQ, add_zero] at hF
  dsimp only [gF]; rw [hF, aVal_dF0_pA R l hl hx]
  change _ + (srAct R (pA R l hl) (sInc R n x) - sInc R n (gmAct R (pA R l hl) x) + _) = _
  abel

private lemma aVal_gF_deg0 {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = 0)
    (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      (pA (withPin := false) R l hl) x = 0 := by
  induction x using DirectSum.Decomposition.inductionOn (graphMod R false (n + 1)).grading with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | @homogeneous m x =>
    rw [aVal_gF_eq_sub_QNu R l hl x.2, aVal_g0_deg0 R l hl hd]
    have hb : p1LabelBoundary (withPin := false) R l = 0 := by
      cases l <;> first | rfl | simp [P1Label.deg] at hd
    rw [hb, aVal_zero, smul_zero, add_zero]

private lemma aVal_gF_add {n : ℕ} (a b : pathAlgebra R (P1V false)) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) (a + b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) a x +
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) b x :=
  aVal_add (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) a b x

private lemma aVal_gF_sub {n : ℕ} (a b : pathAlgebra R (P1V false)) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) (a - b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) a x -
        aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) b x :=
  aVal_sub (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) a b x

private lemma aVal_gF_neg {n : ℕ} (a : pathAlgebra R (P1V false)) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) (-a) x =
      -aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) a x :=
  aVal_neg (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) a x

private lemma aVal_gF_mul {n : ℕ} (a b : pathAlgebra R (P1V false)) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) (a * b) x =
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) b (gmAct R a x) +
        srAct R b (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) a x) :=
  aVal_mul (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) a b x

private lemma aVal_gF_dd_pA {n : ℕ} {m : ℤ} (l : P1Label) (hl : l.isPin = false)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading m) :
    (succRow R false n).d (aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
        (pA (withPin := false) R l hl) x) =
      m.negOnePow • aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
        (p1LabelBoundary R l) x := by
  have h := aVal_d_dd (p1F R) (graphMod R false (n + 1)) (succRow R false n) rfl (FF R n)
    (fun z ↦ by rw [vVal_FF]; exact sD_sInc R n z) (pA (withPin := false) R l hl) hx
  rwa [show (p1F R).algebra.d (pA R l hl) = p1LabelBoundary R l from p1Alg_d_pA R l hl] at h

private lemma succRow_eq_zero_of_neg1_ne7 {n : ℕ} {y : (succRow R false n).M}
    (hy : y ∈ (succRow R false n).grading (-1)) {v : Fin 8} (hv : v ≠ 7)
    (hcut : srAct R (eP1 (withPin := false) R v) y = y) : y = 0 := by
  have hm := (mem_succRow_grading_iff R).mp hy
  refine row_ext R (fun i ↦ ?_) (fun i ↦ (hm i).2 (by cases i <;> simp [SuccIdx.deg]))
  cases i with
  | q1r => rw [← hcut, succRow_r0_idem, ite_eq_right (by simpa [SuccIdx.vert] using hv.symm), r0_zero]
  | _ => exact (hm _).1 (by simp [SuccIdx.deg])

private lemma aVal_gF_hnon_deg1 {n : ℕ} (l' : P1Label) (hl' : l'.isPin = false)
    (hc : match l' with
      | .qR _ _ | .vzR _ _ | .mnR _ _ | .cR _ | .abvR 0 _ | .abvR 1 _
      | .rel1 _ | .rel2 | .rel4 _ | .rel5 _ | .h0 | .iotaR0 | .iotaRX | .iotaRY
      | .rel7_1 | .rel7_0 => True
      | _ => False)
    {y : (graphMod R false (n + 1)).M} (hy : y ∈ (graphMod R false (n + 1)).grading 1) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) (pA R l' hl') y = 0 := by
  rw [aVal_gF_eq_sub_QNu R l' hl' hy]
  have hg0' : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (g0 R n) (pA R l' hl') y = 0 := by
    cases l' with
    | h0 => exact aVal_g0_h0_iotaR R .h0 rfl hy (Or.inl rfl)
    | iotaR0 => exact aVal_g0_h0_iotaR R .iotaR0 rfl hy (Or.inr (Or.inl rfl))
    | iotaRX => exact aVal_g0_h0_iotaR R .iotaRX rfl hy (Or.inr (Or.inr (Or.inl rfl)))
    | iotaRY => exact aVal_g0_h0_iotaR R .iotaRY rfl hy (Or.inr (Or.inr (Or.inr rfl)))
    | rel7_1 => exact aVal_g0_rel7_1 R hy
    | rel7_0 => exact aVal_g0_rel7_0 R hy
    | abvR w k => fin_cases w <;> first | exact aVal_g0_neg1_easy R _ rfl hy trivial | exact hc.elim
    | _ => exact aVal_g0_neg1_easy R _ hl' hy hc
  have hq' : aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n)
      (p1LabelBoundary R l') y = 0 := by
    cases l' <;> first | exact hc.elim | skip
    all_goals try (rename_i w k; fin_cases w <;> fin_cases k)
    all_goals try (rename_i k; fin_cases k)
    all_goals first | exact hc.elim | (
      dsimp only [p1LabelBoundary, dot3, dot4, lhs4, pa0, pa1, pb0, pb1, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
      simp only [aVal_QNu_add, aVal_QNu_sub, aVal_QNu_neg, aVal_QNu_mul,
        xP, yP, xR, yR, xQ, yQ, ah1, ah0, aiota1, aiota00, aiota01, aa, ab, ac,
        aM, aN, at_, ag, aq0, aq1, aV, aZ, aVal_QNu_pA, srAct_zero_right,
        add_zero, sub_zero, sub_self, neg_zero, zero_add, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk];
      try simp [srAct_zero_right])
  rw [hg0', hq', smul_zero, add_zero]

private lemma aVal_QNu_av {n : ℕ} (k : Fin 3) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n)
        (pA (withPin := false) R (.abv 2 k) rfl) x =
      qNuTerm R n k x :=
  aVal_QNu_pA R (.abv 2 k) rfl x

private lemma aVal_QNu_ne_av {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (h : match l with | .abv 2 _ => False | _ => True) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (QNu R n)
        (pA (withPin := false) R l hl) x = 0 := by
  rw [aVal_QNu_pA]; cases l with
  | abv w k => fin_cases w <;> first | rfl | exact h.elim
  | _ => rfl

private lemma qNuTerm_succ3 (m' : ℕ) (k : Fin 3) (w : Fin (m' + 1) → R) :
    qNuTerm R (m' + 3) k (rawAt1LM R (m' + 4) 3 w) =
      match k with
      | 0 => aVal (p1F R) (graphMod R false (m' + 4)) (succRow R false (m' + 3)) (g0 R (m' + 3))
          (ar3 R 0) (rawAt1LM R (m' + 4) 1 (polyMulX R (m' + 1) w))
      | 1 => aVal (p1F R) (graphMod R false (m' + 4)) (succRow R false (m' + 3)) (g0 R (m' + 3))
          (ar3 R 1) (rawAt1LM R (m' + 4) 1 (polyMulX R (m' + 1) w))
      | 2 => aVal (p1F R) (graphMod R false (m' + 4)) (succRow R false (m' + 3)) (g0 R (m' + 3))
          (avR R 3) (rawAt1LM R (m' + 4) 2 (polyMulX R (m' + 1) w)) := by
  have hp : proj1LM R (m' + 4) 3 (rawAt1LM R (m' + 4) 3 w) = w := by simp [proj1LM, rawAt1LM, rawAt]
  fin_cases k <;> (dsimp only [qNuTerm, LinearMap.comp_apply, Fin.isValue, Fin.zero_eta,
    Fin.mk_one, Fin.reduceFinMk]; rw [hp])

set_option maxHeartbeats 4000000 in
private lemma aVal_gF_nu_deg1 (m : ℕ) :
    (∀ (k : Fin 2) (w : Fin (graphDim1 (m + 3) 1) → R),
      aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
        (ar3 R k) (rawAt1LM R (m + 3) 1 w) = 0) ∧
    (∀ (k : Fin 4) (w : Fin (graphDim1 (m + 3) 2) → R),
      aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
        (avR R k) (rawAt1LM R (m + 3) 2 w) = 0) := by
    let r : Fin 2 → (Fin (m + 1) → R) →ₗ[R] (succRow R false (m + 2)).M := fun k ↦
      (aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (g0 R (m + 2))
        (ar3 R k)).comp (rawAt1LM R (m + 3) 1)
    let Φ : Fin 4 → (Fin (m + 1) → R) →ₗ[R] (succRow R false (m + 2)).M := fun k ↦
      (aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (g0 R (m + 2))
        (avR R k)).comp (rawAt1LM R (m + 3) 2)
    have hxP : ∀ u : Fin (m + 2) → R,
        gmAct R (xP R) (rawAt1LM R (m + 3) 0 u) = rawAt1LM R (m + 3) 1 (dualMulX R (m + 1) u) := fun u ↦ by
      rw [gmAct_pA]; dsimp only [rawAt1LM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [rawAt_labelEnd_deg0 R (.kron 0 true) rfl]; rfl
    have hyP : ∀ u : Fin (m + 2) → R,
        gmAct R (yP R) (rawAt1LM R (m + 3) 0 u) = rawAt1LM R (m + 3) 1 (dualMulY R (m + 1) u) := fun u ↦ by
      rw [gmAct_pA]; dsimp only [rawAt1LM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [rawAt_labelEnd_deg0 R (.kron 0 false) rfl]; rfl
    have hh1 : ∀ w : Fin (m + 1) → R,
        gmAct R (ah1 R) (rawAt1LM R (m + 3) 1 w) = rawAt1LM R (m + 3) 2 w := fun w ↦ by
      rw [gmAct_pA]; dsimp only [rawAt1LM, LinearMap.coe_mk, AddHom.coe_mk]
      rw [rawAt_labelEnd_deg0 R .h1 rfl]; rfl
    have hrel3S : ∀ (s : Fin 3) (u : Fin (m + 2) → R),
        aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (g0 R (m + 2))
          (p1LabelBoundary R (.rel3S s)) (rawAt1LM R (m + 3) 0 u) = 0 := fun s u ↦ by
      have hu := rawAt1LM_mem1 R (m + 3) 0 u
      have hdd := aVal_g0_dd_pA R (.rel3S s) rfl hu
      have hz : aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (g0 R (m + 2))
          (pA R (.rel3S s) rfl) (rawAt1LM R (m + 3) 0 u) = 0 :=
        succRow_eq_zero_of_neg1_ne7 R (aVal_g0_pA_mem R (.rel3S s) rfl hu)
          (show (P1Label.rel3S s).src ≠ 7 by simp [P1Label.src])
          (aVal_g0_cut R (.rel3S s) rfl _)
      rw [hz, map_zero, Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
        neg_smul, one_smul] at hdd
      exact neg_eq_zero.mp hdd.symm
    have h0_eq : ∀ u : Fin (m + 2) → R, r 0 (dualMulY R (m + 1) u) = Φ 0 (dualMulX R (m + 1) u) := fun u ↦ by
      have hu := rawAt1LM_mem1 R (m + 3) 0 u
      have h := hrel3S 0 u
      dsimp only [p1LabelBoundary] at h
      rw [aVal_g0_sub, aVal_g0_sub, aVal_g0_add, aVal_g0_mul, aVal_g0_mul, aVal_g0_mul, aVal_g0_mul,
        gmAct_mul, aVal_g0_deg0 R (.kron 0 false) rfl rfl, aVal_g0_deg0 R (.kron 0 true) rfl rfl,
        aVal_g0_deg0 R .h1 rfl rfl, aVal_g0_deg0 R (.abv 2 0) rfl rfl,
        aVal_g0_h0_iotaR R .h0 rfl hu (Or.inl rfl),
        aVal_g0_neg1_easy R (.mnR 0 false) rfl hu trivial,
        hxP, hyP, hh1] at h
      simp only [srAct_zero_right, add_zero, zero_add, sub_zero] at h
      exact sub_eq_zero.mp h
    have h1_eq : ∀ u : Fin (m + 2) → R,
        r 0 (dualMulX R (m + 1) u) - r 1 (dualMulY R (m + 1) u) = Φ 1 (dualMulX R (m + 1) u) := fun u ↦ by
      have hu := rawAt1LM_mem1 R (m + 3) 0 u
      have h := hrel3S 1 u
      dsimp only [p1LabelBoundary] at h
      rw [aVal_g0_sub, aVal_g0_sub, aVal_g0_sub, aVal_g0_add, aVal_g0_neg, aVal_g0_mul, aVal_g0_mul,
        aVal_g0_mul, aVal_g0_mul, aVal_g0_mul, gmAct_mul,
        aVal_g0_deg0 R (.kron 0 false) rfl rfl, aVal_g0_deg0 R (.kron 0 true) rfl rfl,
        aVal_g0_deg0 R .h1 rfl rfl, aVal_g0_deg0 R (.abv 2 1) rfl rfl,
        aVal_g0_h0_iotaR R .h0 rfl hu (Or.inl rfl),
        aVal_g0_neg1_easy R (.mnR 0 true) rfl hu trivial,
        hxP, hyP, hh1] at h
      simp only [srAct_zero_right, add_zero, zero_add, sub_zero, neg_zero] at h
      exact sub_eq_zero.mp h
    have h2_eq : ∀ u : Fin (m + 2) → R,
        r 1 (dualMulX R (m + 1) u) = Φ 2 (dualMulX R (m + 1) u) + Φ 3 (dualMulY R (m + 1) u) := fun u ↦ by
      have hu := rawAt1LM_mem1 R (m + 3) 0 u
      have h := hrel3S 2 u
      dsimp only [p1LabelBoundary] at h
      rw [aVal_g0_sub, aVal_g0_add, aVal_g0_add, aVal_g0_neg] at h
      repeat rw [aVal_g0_mul] at h
      repeat rw [gmAct_mul] at h
      simp only [aVal_g0_deg0 R (.kron 0 false) rfl rfl, aVal_g0_deg0 R (.kron 0 true) rfl rfl,
        aVal_g0_deg0 R .h1 rfl rfl, aVal_g0_deg0 R (.abv 2 2) rfl rfl,
        aVal_g0_h0_iotaR R .h0 rfl hu (Or.inl rfl),
        hxP, hyP, hh1, srAct_zero_right, add_zero, zero_add, neg_zero] at h
      exact sub_eq_zero.mp h
    cases m with
    | zero =>
      have hr0 : ∀ w : Fin 1 → R, r 0 w = 0 := fun w ↦ by
        have h := h0_eq (fun i ↦ if i.1 = 1 then w 0 else 0)
        rw [show dualMulY R 1 (fun i ↦ if i.1 = 1 then w 0 else 0) = w from
              funext fun j ↦ by fin_cases j; rfl,
            show dualMulX R 1 (fun i ↦ if i.1 = 1 then w 0 else 0) = 0 from
              funext fun j ↦ by fin_cases j; rfl, map_zero] at h
        exact h
      have hr1 : ∀ w : Fin 1 → R, r 1 w = 0 := fun w ↦ by
        have h := h1_eq (fun i ↦ if i.1 = 1 then w 0 else 0)
        rw [show dualMulY R 1 (fun i ↦ if i.1 = 1 then w 0 else 0) = w from
              funext fun j ↦ by fin_cases j; rfl,
            show dualMulX R 1 (fun i ↦ if i.1 = 1 then w 0 else 0) = 0 from
              funext fun j ↦ by fin_cases j; rfl, map_zero, map_zero, zero_sub, neg_eq_zero] at h
        exact h
      have hΦ0 : ∀ w : Fin 1 → R, Φ 0 w = 0 := fun w ↦ by
        have h := h0_eq (fun i ↦ if i.1 = 0 then w 0 else 0)
        rw [show dualMulX R 1 (fun i ↦ if i.1 = 0 then w 0 else 0) = w from
              funext fun j ↦ by fin_cases j; rfl, hr0] at h
        exact h.symm
      have hΦ1 : ∀ w : Fin 1 → R, Φ 1 w = 0 := fun w ↦ by
        have h := h1_eq (fun i ↦ if i.1 = 0 then w 0 else 0)
        rw [show dualMulX R 1 (fun i ↦ if i.1 = 0 then w 0 else 0) = w from
              funext fun j ↦ by fin_cases j; rfl, hr0, hr1, sub_self] at h
        exact h.symm
      have hΦ3 : ∀ w : Fin 1 → R, Φ 3 w = 0 := fun w ↦ by
        have h := h2_eq (fun i ↦ if i.1 = 1 then w 0 else 0)
        rw [show dualMulY R 1 (fun i ↦ if i.1 = 1 then w 0 else 0) = w from
              funext fun j ↦ by fin_cases j; rfl,
            show dualMulX R 1 (fun i ↦ if i.1 = 1 then w 0 else 0) = 0 from
              funext fun j ↦ by fin_cases j; rfl, map_zero, map_zero] at h
        simpa using h.symm
      have hΦ2 : ∀ w : Fin 1 → R, Φ 2 w = 0 := fun w ↦ by
        have h := h2_eq (fun i ↦ if i.1 = 0 then w 0 else 0)
        rw [show dualMulX R 1 (fun i ↦ if i.1 = 0 then w 0 else 0) = w from
              funext fun j ↦ by fin_cases j; rfl, hr1, hΦ3, add_zero] at h
        exact h.symm
      constructor
      · intro k w; rw [aVal_gF_eq_sub_QNu R (.rel3 k) rfl (rawAt1LM_mem1 R 3 1 w)]
        fin_cases k <;> simp [p1LabelBoundary, aVal_QNu_sub, aVal_QNu_mul, aVal_QNu_pA, qNuTerm,
          srAct_zero_right, show aVal _ _ _ (g0 R 2) (ar3 R _) (rawAt1LM R 3 1 w) = r _ w from rfl,
          hr0, hr1]
      · intro k w; rw [aVal_gF_eq_sub_QNu R (.abvR 2 k) rfl (rawAt1LM_mem1 R 3 2 w)]
        fin_cases k <;> simp [p1LabelBoundary, aVal_QNu_sub, aVal_QNu_mul, aVal_QNu_pA, qNuTerm,
          srAct_zero_right, show aVal _ _ _ (g0 R 2) (avR R _) (rawAt1LM R 3 2 w) = Φ _ w from rfl,
          hΦ0, hΦ1, hΦ2, hΦ3]
    | succ m' =>
      have hsing_x : ∀ c : R, dualMulX R (m' + 2) (Pi.single ⟨m' + 2, by omega⟩ c) = 0 := fun c ↦
        funext fun j ↦ by
          have hne : j.castSucc ≠ ⟨m' + 2, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp only [Fin.val_castSucc] at this; have := j.2; omega
          simp [dualMulX, Pi.single_eq_of_ne hne]
      have hsing_y : ∀ c : R, dualMulY R (m' + 2) (Pi.single ⟨m' + 2, by omega⟩ c) =
          Pi.single ⟨m' + 1, by omega⟩ c := fun c ↦
        funext fun j ↦ by
          simp only [dualMulY, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_mk]
          by_cases hj : j.1 = m' + 1 <;> simp [hj]
      have hr0_top : ∀ c : R, r 0 (Pi.single ⟨m' + 1, by omega⟩ c) = 0 := fun c ↦ by
        have h := h0_eq (Pi.single ⟨m' + 2, by omega⟩ c); rwa [hsing_x, hsing_y, map_zero] at h
      have hr1_top : ∀ c : R, r 1 (Pi.single ⟨m' + 1, by omega⟩ c) = 0 := fun c ↦ by
        have h := h1_eq (Pi.single ⟨m' + 2, by omega⟩ c)
        rwa [hsing_x, hsing_y, map_zero, map_zero, zero_sub, neg_eq_zero] at h
      have hΦ3_top : ∀ c : R, Φ 3 (Pi.single ⟨m' + 1, by omega⟩ c) = 0 := fun c ↦ by
        have h := h2_eq (Pi.single ⟨m' + 2, by omega⟩ c)
        rw [hsing_x, hsing_y, map_zero, map_zero, zero_add] at h; exact h.symm
      have hdecomp : ∀ w : Fin (m' + 2) → R,
          w = polyMulX R (m' + 1) (dualMulX R (m' + 1) w) + Pi.single ⟨m' + 1, by omega⟩ (w ⟨m' + 1, by omega⟩) :=
        fun w ↦ funext fun j ↦ by
          simp only [Pi.add_apply, polyMulX, dualMulX, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, Fin.ext_iff, Fin.val_mk]
          by_cases hj : j.1 < m' + 1
          · rw [dite_eq_left hj, ite_eq_right (by omega), add_zero]; rfl
          · rw [dite_eq_right hj, ite_eq_left (by have := j.2; omega), zero_add]
            exact congrArg w (Fin.ext (by have := j.2; simp only [Fin.val_mk]; omega))
      have hdx_px : ∀ w : Fin (m' + 2) → R, dualMulX R (m' + 2) (polyMulX R (m' + 2) w) = w := fun w ↦
        funext fun j ↦ by simp [dualMulX, polyMulX, j.2]
      have hdy_px : ∀ w : Fin (m' + 2) → R,
          dualMulY R (m' + 2) (polyMulX R (m' + 2) w) = polyMulX R (m' + 1) (dualMulY R (m' + 1) w) := fun w ↦
        funext fun j ↦ by
          simp only [dualMulY, polyMulX, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_succ]
          by_cases hj : j.1 < m' + 1
          · rw [dite_eq_left (by omega), dite_eq_left hj]; rfl
          · rw [dite_eq_right (by omega), dite_eq_right hj]
      have h_id_r0 : ∀ w, r 0 (polyMulX R (m' + 1) (dualMulX R (m' + 1) w)) = r 0 w := fun w ↦ by
        conv_rhs => rw [hdecomp w]; rw [map_add, hr0_top, add_zero]
      have h_id_r1 : ∀ w, r 1 (polyMulX R (m' + 1) (dualMulX R (m' + 1) w)) = r 1 w := fun w ↦ by
        conv_rhs => rw [hdecomp w]; rw [map_add, hr1_top, add_zero]
      have h_id_Φ3 : ∀ w, Φ 3 (polyMulX R (m' + 1) (dualMulX R (m' + 1) w)) = Φ 3 w := fun w ↦ by
        conv_rhs => rw [hdecomp w]; rw [map_add, hΦ3_top, add_zero]
      have hxR : ∀ w : Fin (m' + 2) → R,
          gmAct R (xR R) (rawAt1LM R (m' + 4) 2 w) = rawAt1LM R (m' + 4) 3 (dualMulX R (m' + 1) w) := fun w ↦ by
        rw [gmAct_pA]; dsimp only [rawAt1LM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [rawAt_labelEnd_deg0 R (.kron 1 true) rfl, map_zero]; rfl
      have hyR : ∀ w : Fin (m' + 2) → R,
          gmAct R (yR R) (rawAt1LM R (m' + 4) 2 w) = rawAt1LM R (m' + 4) 3 (dualMulY R (m' + 1) w) := fun w ↦ by
        rw [gmAct_pA]; dsimp only [rawAt1LM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [rawAt_labelEnd_deg0 R (.kron 1 false) rfl, map_zero]; rfl
      have hpr3 : ∀ s : Fin (m' + 1) → R, proj1LM R (m' + 4) 3 (rawAt1LM R (m' + 4) 3 s) = s := fun s ↦ by
        simp [proj1LM, rawAt1LM, rawAt]
      constructor
      · intro k w
        rw [aVal_gF_eq_sub_QNu R (.rel3 k) rfl (rawAt1LM_mem1 R (m' + 4) 1 w), Int.negOnePow_one,
          Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
        fin_cases k
        · dsimp only [p1LabelBoundary, Fin.isValue, Fin.zero_eta]
          rw [aVal_QNu_sub, aVal_QNu_mul, aVal_QNu_mul, gmAct_mul,
            aVal_QNu_ne_av R .h1 rfl trivial, aVal_QNu_ne_av R (.kron 1 true) rfl trivial,
            aVal_QNu_ne_av R (.mn 0) rfl trivial, aVal_QNu_av R 0,
            srAct_zero_right, add_zero, srAct_zero_right, add_zero,
            sub_zero, hh1, hxR, qNuTerm_succ3 R m' 0]
          exact add_neg_eq_zero.mpr (h_id_r0 w).symm
        · dsimp only [p1LabelBoundary, Fin.isValue, Fin.mk_one]
          rw [aVal_QNu_mul, aVal_QNu_mul, gmAct_mul,
            aVal_QNu_ne_av R .h1 rfl trivial, aVal_QNu_ne_av R (.kron 1 true) rfl trivial,
            aVal_QNu_av R 1, srAct_zero_right, add_zero, srAct_zero_right, add_zero,
            hh1, hxR, qNuTerm_succ3 R m' 1]
          exact add_neg_eq_zero.mpr (h_id_r1 w).symm
      · intro k w
        rw [aVal_gF_eq_sub_QNu R (.abvR 2 k) rfl (rawAt1LM_mem1 R (m' + 4) 2 w), Int.negOnePow_one,
          Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul]
        fin_cases k
        · dsimp only [p1LabelBoundary, Fin.isValue, Fin.zero_eta]
          rw [aVal_QNu_mul, aVal_QNu_ne_av R (.kron 1 false) rfl trivial, aVal_QNu_av R 0,
            srAct_zero_right, add_zero, hyR, qNuTerm_succ3 R m' 0]
          have h := h0_eq (polyMulX R (m' + 2) w); rw [hdx_px, hdy_px] at h
          exact add_neg_eq_zero.mpr h.symm
        · dsimp only [p1LabelBoundary, Fin.isValue, Fin.mk_one]
          rw [aVal_QNu_sub, aVal_QNu_mul, aVal_QNu_mul,
            aVal_QNu_ne_av R (.kron 1 true) rfl trivial, aVal_QNu_ne_av R (.kron 1 false) rfl trivial,
            aVal_QNu_av R 0, aVal_QNu_av R 1,
            srAct_zero_right, add_zero, srAct_zero_right, add_zero,
            hxR, hyR, qNuTerm_succ3 R m' 0, qNuTerm_succ3 R m' 1]
          have h := h1_eq (polyMulX R (m' + 2) w); rw [hdx_px, hdy_px] at h
          exact add_neg_eq_zero.mpr (by
            change Φ 1 w = r 0 (polyMulX R (m' + 1) (dualMulX R (m' + 1) w)) -
              r 1 (polyMulX R (m' + 1) (dualMulY R (m' + 1) w))
            rw [h_id_r0, h])
        · dsimp only [p1LabelBoundary, Fin.isValue, Fin.reduceFinMk]
          rw [aVal_QNu_sub, aVal_QNu_mul, aVal_QNu_mul,
            aVal_QNu_ne_av R (.kron 1 true) rfl trivial, aVal_QNu_ne_av R (.kron 1 false) rfl trivial,
            aVal_QNu_av R 1, aVal_QNu_av R 2,
            srAct_zero_right, add_zero, srAct_zero_right, add_zero,
            hxR, hyR, qNuTerm_succ3 R m' 1, qNuTerm_succ3 R m' 2]
          have h := h2_eq (polyMulX R (m' + 2) w); rw [hdx_px, hdy_px] at h
          exact add_neg_eq_zero.mpr (by
            change Φ 2 w = r 1 (polyMulX R (m' + 1) (dualMulX R (m' + 1) w)) -
              Φ 3 (polyMulX R (m' + 1) (dualMulY R (m' + 1) w))
            rw [h_id_r1, h]; abel)
        · dsimp only [p1LabelBoundary, Fin.isValue, Fin.reduceFinMk]
          rw [aVal_QNu_mul, aVal_QNu_ne_av R (.kron 1 true) rfl trivial, aVal_QNu_av R 2,
            srAct_zero_right, add_zero, hxR, qNuTerm_succ3 R m' 2]
          exact add_neg_eq_zero.mpr (h_id_Φ3 w).symm
set_option maxHeartbeats 800000 in
private lemma aVal_gF_neg1_deg1 {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = -1)
    {x : (graphMod R false (n + 1)).M} (hx : x ∈ (graphMod R false (n + 1)).grading 1) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      (pA (withPin := false) R l hl) x = 0 := by
  have hnon : ∀ (l' : P1Label) (hl' : l'.isPin = false), _ → ∀ y, y ∈ (graphMod R false (n + 1)).grading 1 →
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) (pA R l' hl') y = 0 :=
    fun l' hl' hc _ hy ↦ aVal_gF_hnon_deg1 R l' hl' hc hy
  have hnu := aVal_gF_nu_deg1 R
  have hcut_raw : ∀ (v : Fin 8) (y : (graphMod R false (n + 1)).M),
      y ∈ (graphMod R false (n + 1)).grading 1 →
      gmAct R (eP1 (withPin := false) R v) y = rawAt1LM R (n + 1) v (y v).2 := fun v y hy ↦
    funext fun w ↦ by
      rw [gmAct_idem]; by_cases hw : w = v
      · subst hw; simp [rawAt1LM, rawAt]; exact Prod.ext (hy w) rfl
      · simp [rawAt1LM, rawAt, hw]
  have hrel3_all : ∀ (k : Fin 2) y, y ∈ (graphMod R false (n + 1)).grading 1 →
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) (ar3 R k) y = 0 := fun k y hy ↦ by
    change aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      (ofArrow ⟨.rel3 k, Or.inr rfl, rfl, rfl⟩) y = 0
    rw [← aVal_ofArrow_target (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      ⟨.rel3 k, Or.inr rfl, rfl, rfl⟩ y]
    change aVal _ _ _ (gF R n) (ar3 R k) (gmAct R (eP1 R 1) y) = 0
    rw [hcut_raw 1 y hy]; rcases n with _ | _ | m
    · rw [show (y 1).2 = 0 from Subsingleton.elim _ _, map_zero, map_zero]
    · rw [show (y 1).2 = 0 from Subsingleton.elim _ _, map_zero, map_zero]
    · exact (hnu m).1 k _
  have havR_all : ∀ (k : Fin 4) y, y ∈ (graphMod R false (n + 1)).grading 1 →
      aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) (avR R k) y = 0 := fun k y hy ↦ by
    change aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      (ofArrow ⟨.abvR 2 k, Or.inr rfl, rfl, rfl⟩) y = 0
    rw [← aVal_ofArrow_target (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      ⟨.abvR 2 k, Or.inr rfl, rfl, rfl⟩ y]
    change aVal _ _ _ (gF R n) (avR R k) (gmAct R (eP1 R 2) y) = 0
    rw [hcut_raw 2 y hy]; rcases n with _ | _ | m
    · rw [show (y 2).2 = 0 from Subsingleton.elim _ _, map_zero, map_zero]
    · rw [show (y 2).2 = 0 from Subsingleton.elim _ _, map_zero, map_zero]
    · exact (hnu m).2 k _
  cases l with
  | rel3 k => exact hrel3_all k x hx
  | abvR w k =>
    fin_cases w
    · exact hnon (.abvR 0 k) rfl trivial x hx
    · exact hnon (.abvR 1 k) rfl trivial x hx
    · exact havR_all k x hx
  | rel6 k =>
    change aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      (ofArrow ⟨.rel6 k, Or.inr rfl, rfl, rfl⟩) x = 0
    rw [← aVal_ofArrow_target (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      ⟨.rel6 k, Or.inr rfl, rfl, rfl⟩ x]
    change aVal _ _ _ (gF R n) (ar6 R k) (gmAct R (eP1 R 1) x) = 0
    rw [hcut_raw 1 x hx]
    rcases n with _ | _ | m
    · rw [show (x 1).2 = 0 from Subsingleton.elim _ _, map_zero, map_zero]
    · rw [show (x 1).2 = 0 from Subsingleton.elim _ _, map_zero, map_zero]
    · have hrel6S : ∀ (s : Fin 5) (u : Fin (m + 2) → R),
          aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
            (p1LabelBoundary R (.rel6S s)) (rawAt1LM R (m + 3) 0 u) = 0 := fun s u ↦ by
        have hu := rawAt1LM_mem1 R (m + 3) 0 u
        have hdd := aVal_gF_dd_pA R (.rel6S s) rfl hu
        have hz : aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
            (pA R (.rel6S s) rfl) (rawAt1LM R (m + 3) 0 u) = 0 :=
          succRow_eq_zero_of_neg1_ne7 R (aVal_gF_pA_mem R (.rel6S s) rfl hu)
            (show (P1Label.rel6S s).src ≠ 7 by simp [P1Label.src])
            (aVal_ofArrow_source (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
              ⟨.rel6S s, Or.inr rfl, rfl, rfl⟩ _)
        rw [hz, map_zero, Int.negOnePow_one, Units.smul_def, Units.val_neg, Units.val_one,
          neg_smul, one_smul] at hdd
        exact neg_eq_zero.mp hdd.symm
      have hxP_surj : ∀ w : Fin (m + 1) → R,
          gmAct R (xP R) (rawAt1LM R (m + 3) 0 (polyMulX R (m + 1) w)) = rawAt1LM R (m + 3) 1 w := fun w ↦ by
        rw [gmAct_pA]; dsimp only [rawAt1LM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [rawAt_labelEnd_deg0 R (.kron 0 true) rfl]
        change rawAt (n := m + 3) R 1 _ _ = rawAt (n := m + 3) R 1 0 w
        exact congrArg₂ (rawAt (n := m + 3) R 1) (map_zero _) (funext fun j ↦ by
          have hj := j.2; simp only [graphDim1] at hj
          simp [graphAct11, dualMulX, polyMulX]; omega)
      have hyP_surj : ∀ w : Fin (m + 1) → R,
          gmAct R (yP R) (rawAt1LM R (m + 3) 0 (polyMulY R (m + 1) w)) = rawAt1LM R (m + 3) 1 w := fun w ↦ by
        rw [gmAct_pA]; dsimp only [rawAt1LM, LinearMap.coe_mk, AddHom.coe_mk]
        rw [rawAt_labelEnd_deg0 R (.kron 0 false) rfl]
        change rawAt (n := m + 3) R 1 _ _ = rawAt (n := m + 3) R 1 0 w
        exact congrArg₂ (rawAt (n := m + 3) R 1) (map_zero _) (funext fun j ↦ by simp [graphAct11, dualMulY, polyMulY])
      have hspa : ∀ u : Fin (m + 2) → R,
          aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
            (spa0 R) (rawAt1LM R (m + 3) 0 u) = 0 ∧
          aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
            (spa2 R) (rawAt1LM R (m + 3) 0 u) = 0 := fun u ↦ by
        have hu := rawAt1LM_mem1 R (m + 3) 0 u
        have h1 := gmAct_pA_mem1 R .h1 rfl rfl (gmAct_pA_mem1 R (.kron 0 true) rfl rfl hu)
        have h2 := gmAct_pA_mem1 R .h1 rfl rfl (gmAct_pA_mem1 R (.kron 0 false) rfl rfl hu)
        constructor
        · dsimp only [spa0]
          rw [aVal_gF_add, aVal_gF_mul, aVal_gF_mul, aVal_gF_mul, gmAct_mul,
            aVal_gF_deg0 R (.kron 0 true) rfl rfl, aVal_gF_deg0 R .h1 rfl rfl,
            aVal_gF_deg0 R (.abv 0 0) rfl rfl, hnon .h0 rfl trivial _ hu,
            hnon (.abvR 0 0) rfl trivial _ h1]
          simp only [srAct_zero_right, add_zero]
        · dsimp only [spa2]
          rw [aVal_gF_add, aVal_gF_add, aVal_gF_neg]
          repeat rw [aVal_gF_mul]
          repeat rw [gmAct_mul]
          rw [aVal_gF_deg0 R (.kron 0 true) rfl rfl, aVal_gF_deg0 R (.kron 0 false) rfl rfl,
            aVal_gF_deg0 R .h1 rfl rfl, aVal_gF_deg0 R .h1 rfl rfl,
            aVal_gF_deg0 R (.abv 0 2) rfl rfl, hnon .h0 rfl trivial _ hu,
            hnon (.abvR 0 2) rfl trivial _ h1, hnon (.abvR 0 3) rfl trivial _ h2]
          simp only [srAct_zero_right, add_zero, neg_zero]
      have h6_kill : ∀ (u : Fin (m + 2) → R) (j1 : Fin 3) (j2 : Fin 4),
          aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
            (aiotaRY R * (aa R j1 - av R j1) * at_ R) (rawAt1LM R (m + 3) 0 u) = 0 ∧
          aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
            (aiotaR0 R * (aa R j1 - av R j1) * at_ R) (rawAt1LM R (m + 3) 0 u) = 0 ∧
          aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
            (aiotaRX R * (aa R j1 - av R j1) * at_ R) (rawAt1LM R (m + 3) 0 u) = 0 ∧
          aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
            (aiota00 R * (aaR R j2 - avR R j2) * at_ R) (rawAt1LM R (m + 3) 0 u) = 0 ∧
          aVal (p1F R) (graphMod R false (m + 3)) (succRow R false (m + 2)) (gF R (m + 2))
            (aiota01 R * (aaR R j2 - avR R j2) * at_ R) (rawAt1LM R (m + 3) 0 u) = 0 := fun u j1 j2 ↦ by
        have hu := rawAt1LM_mem1 R (m + 3) 0 u
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [aVal_gF_mul, aVal_gF_mul, aVal_gF_sub, aVal_gF_deg0 R .t rfl rfl,
            aVal_gF_deg0 R (.abv 0 j1) rfl rfl, aVal_gF_deg0 R (.abv 2 j1) rfl rfl,
            hnon .iotaRY rfl trivial _ hu, sub_self, srAct_zero_right, add_zero, srAct_zero_right, add_zero]
        · rw [aVal_gF_mul, aVal_gF_mul, aVal_gF_sub, aVal_gF_deg0 R .t rfl rfl,
            aVal_gF_deg0 R (.abv 0 j1) rfl rfl, aVal_gF_deg0 R (.abv 2 j1) rfl rfl,
            hnon .iotaR0 rfl trivial _ hu, sub_self, srAct_zero_right, add_zero, srAct_zero_right, add_zero]
        · rw [aVal_gF_mul, aVal_gF_mul, aVal_gF_sub, aVal_gF_deg0 R .t rfl rfl,
            aVal_gF_deg0 R (.abv 0 j1) rfl rfl, aVal_gF_deg0 R (.abv 2 j1) rfl rfl,
            hnon .iotaRX rfl trivial _ hu, sub_self, srAct_zero_right, add_zero, srAct_zero_right, add_zero]
        · rw [aVal_gF_mul, aVal_gF_mul, aVal_gF_sub, aVal_gF_deg0 R .t rfl rfl,
            aVal_gF_deg0 R .iota00 rfl rfl, hnon (.abvR 0 j2) rfl trivial _ (gmAct_pA_mem1 R .iota00 rfl rfl hu),
            havR_all j2 _ (gmAct_pA_mem1 R .iota00 rfl rfl hu), sub_self, srAct_zero_right, add_zero,
            srAct_zero_right, add_zero]
        · rw [aVal_gF_mul, aVal_gF_mul, aVal_gF_sub, aVal_gF_deg0 R .t rfl rfl,
            aVal_gF_deg0 R .iota01 rfl rfl, hnon (.abvR 0 j2) rfl trivial _ (gmAct_pA_mem1 R .iota01 rfl rfl hu),
            havR_all j2 _ (gmAct_pA_mem1 R .iota01 rfl rfl hu), sub_self, srAct_zero_right, add_zero,
            srAct_zero_right, add_zero]
      set w := (x 1).2
      fin_cases k
      · have h := hrel6S 0 (polyMulY R (m + 1) w)
        dsimp only [p1LabelBoundary] at h
        rw [aVal_gF_sub, aVal_gF_sub, aVal_gF_add, aVal_gF_neg,
          (h6_kill _ 0 0).1, (h6_kill _ 0 0).2.2.2.1, aVal_gF_mul, aVal_gF_mul,
          aVal_gF_deg0 R (.kron 0 false) rfl rfl, aVal_gF_deg0 R .g rfl rfl,
          (hspa _).1, hyP_surj] at h
        simpa [srAct_zero_right] using h
      · have h := hrel6S 1 (polyMulY R (m + 1) w)
        dsimp only [p1LabelBoundary] at h
        rw [aVal_gF_sub, aVal_gF_add, aVal_gF_add, aVal_gF_add, aVal_gF_sub, aVal_gF_neg,
          (h6_kill _ 1 0).1, (h6_kill _ 0 1).2.2.2.1, (h6_kill _ 0 0).2.1, (h6_kill _ 0 0).2.2.2.2,
          aVal_gF_mul, aVal_gF_mul, aVal_gF_deg0 R (.kron 0 false) rfl rfl, aVal_gF_deg0 R .g rfl rfl,
          hnon (.mnR 0 false) rfl trivial _ (rawAt1LM_mem1 R (m + 3) 0 _), hyP_surj] at h
        simpa [srAct_zero_right] using h
      · have h := hrel6S 3 (polyMulX R (m + 1) w)
        dsimp only [p1LabelBoundary] at h
        rw [aVal_gF_sub, aVal_gF_sub, aVal_gF_add, aVal_gF_neg,
          (h6_kill _ 2 0).2.2.1, (h6_kill _ 0 3).2.2.2.2, aVal_gF_mul, aVal_gF_mul,
          aVal_gF_deg0 R (.kron 0 true) rfl rfl, aVal_gF_deg0 R .g rfl rfl,
          (hspa _).2, hxP_surj] at h
        simpa [srAct_zero_right] using h
  | qR _ _ | vzR _ _ | mnR _ _ | cR _ | rel1 _ | rel2 | rel4 _ | rel5 _
  | h0 | iotaR0 | iotaRX | iotaRY | rel7_1 | rel7_0 => exact hnon _ hl trivial x hx
  | eta => simp [P1Label.isPin] at hl
  | _ => simp [P1Label.deg] at hd

private lemma aVal_gF_pA_neg1_all {n : ℕ} (l : P1Label) (hl : l.isPin = false) (hd : l.deg = -1)
    (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      (pA (withPin := false) R l hl) x = 0 := by
  induction x using DirectSum.Decomposition.inductionOn (graphMod R false (n + 1)).grading with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | @homogeneous m x =>
    by_cases h1 : m = 1
    · subst h1; exact aVal_gF_neg1_deg1 R l hl hd x.2
    · by_cases h0 : m = 0
      · subst h0
        refine succRow_d_inj_neg1 R n (by have h := aVal_gF_pA_mem R l hl x.2; rwa [hd, zero_add] at h) ?_
        rw [aVal_gF_dd_pA R l hl x.2]
        cases l <;> first | (simp [P1Label.deg] at hd; done) | (simp [P1Label.isPin] at hl; done) | skip
        all_goals try (rename_i w k; fin_cases w <;> fin_cases k)
        all_goals try (rename_i k; fin_cases k)
        all_goals
          dsimp only [p1LabelBoundary, dot3, dot4, lhs4, pa0, pa1, pb0, pb1, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          simp only [aVal_gF_add, aVal_gF_sub, aVal_gF_neg, aVal_gF_mul,
            xP, yP, xR, yR, xQ, yQ, ah1, ah0, aiota1, aiota00, aiota01, aa, ab, ac, av,
            aM, aN, at_, ag, aq0, aq1, aV, aZ]
          simp [aVal_gF_deg0, P1Label.isPin, P1Label.deg, srAct_zero_right]
      · rw [graphMod_eq_zero_of_ne R h0 h1 x.2, map_zero]

private lemma aVal_gF_pA_leNeg2 {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (hd0 : l.deg ≠ 0) (hd1 : l.deg ≠ -1) (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      (pA (withPin := false) R l hl) x = 0 := by
  induction x using DirectSum.Decomposition.inductionOn (graphMod R false (n + 1)).grading with
  | zero => rw [map_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | @homogeneous m x =>
    by_cases h1 : m = 1
    · subst h1
      by_cases hd2 : l.deg = -2
      · refine succRow_d_inj_neg1 R n (by have h := aVal_gF_pA_mem R l hl x.2; rwa [hd2] at h) ?_
        rw [aVal_gF_dd_pA R l hl x.2]
        have hall : ∀ (b : P1Label) (hb : b.isPin = false) (y : (graphMod R false (n + 1)).M),
            b.deg = 0 ∨ b.deg = -1 →
            aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n) (pA R b hb) y = 0 :=
          fun b hb y h ↦ h.elim (fun h ↦ aVal_gF_deg0 R b hb h y) (fun h ↦ aVal_gF_pA_neg1_all R b hb h y)
        cases l <;> first | (simp [P1Label.deg] at hd2; done) | (simp [P1Label.isPin] at hl; done) | skip
        all_goals try (rename_i k; fin_cases k)
        all_goals
          dsimp only [p1LabelBoundary, dot3, dot4, tele3, tele4, corrS4, corrU4,
            spa0, spa1, spa2, spb0, spb1, spb2, pa0, pa1, pb0, pb1, Fin.isValue,
            Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          simp only [aVal_gF_add, aVal_gF_sub, aVal_gF_neg, aVal_gF_mul,
            xP, yP, xR, yR, xQ, yQ, ah1, ah0, aiota1, aiota00, aiota01, aiotaR0, aiotaRX, aiotaRY,
            aa, ab, ac, av, aaR, abR, acR, avR, aM, aN, aMR, aNR, at_, ag, aq0, aq1, aq0R, aq1R,
            aV, aZ, aVR, aZR, ar1, ar2, ar3, ar4, ar5, ar6, ar7_0, ar7_1]
          simp [hall, P1Label.isPin, P1Label.deg, srAct_zero_right]
      · refine succRow_eq_zero_of_le_neg2 R n (p := 1 + l.deg) ?_ (aVal_gF_pA_mem R l hl x.2)
        cases l <;> simp [P1Label.deg] at hd0 hd1 hd2 ⊢
    · by_cases h0 : m = 0
      · subst h0
        refine succRow_eq_zero_of_le_neg2 R n (p := 0 + l.deg) ?_ (aVal_gF_pA_mem R l hl x.2)
        cases l <;> simp [P1Label.deg] at hd0 hd1 ⊢
      · rw [graphMod_eq_zero_of_ne R h0 h1 x.2, map_zero]

private lemma aVal_gF_pA_all {n : ℕ} (l : P1Label) (hl : l.isPin = false)
    (x : (graphMod R false (n + 1)).M) :
    aVal (p1F R) (graphMod R false (n + 1)) (succRow R false n) (gF R n)
      (pA (withPin := false) R l hl) x = 0 := by
  by_cases hd0 : l.deg = 0
  · exact aVal_gF_deg0 R l hl hd0 x
  · by_cases hd1 : l.deg = -1
    · exact aVal_gF_pA_neg1_all R l hl hd1 x
    · exact aVal_gF_pA_leNeg2 R l hl hd0 hd1 x

private def p1SuccRowQI_false (n : ℕ) :
    (p1QD R false).rightDiagonalResolution (graphMod R false (n + 1)) ⟶ succRow R false n :=
  homOfClosedDiagHom (p1F R) (graphMod R false (n + 1)) (succRow R false n) rfl (FF R n)
    (fun x ↦ by rw [vVal_FF]; exact sD_sInc R n x)
    (fun i j e x ↦ by
      rcases e with ⟨l, hl, rfl, rfl⟩
      have hl' : l.isPin = false := hl.resolve_left (by decide)
      exact aVal_gF_pA_all R l hl' x)

private lemma p1SuccRowQI_false_qi (n : ℕ) :
    QuasiIso ((forgetToCochainComplex (p1Alg R false)).map (p1SuccRowQI_false R n)) :=
  quasiIso_of_vVal_sdr (p1F R) (graphMod R false (n + 1)) (succRow R false n) rfl
    (p1SuccRowQI_false R n) (sProj R n) (sHom R n) (sProj_mem R n) (sHom_mem R n)
    (fun x ↦ by change sProj R n (vVal _ _ _ (FF R n) x) = x; rw [vVal_FF]; exact sProj_sInc R n x)
    (sProj_sD R n)
    (fun y ↦ by
      change vVal _ _ _ (FF R n) (sProj R n y) + (succRow R false n).d (sHom R n y) +
        sHom R n ((succRow R false n).d y) = y
      rw [vVal_FF]; exact sInc_sProj_add_htpy R n y)

end DiagFalse

/-! ## Section 6: Lift to `withPin = true` and derived-category advance theorems -/

section SuccMapPin

local instance (priority := high) : Quiver (Fin 8) := p1DiagQuiver true
local instance (priority := high) (i j : Fin 8) : DecidableEq (i ⟶ j) := Classical.decEq _

private abbrev p1T (R : Type) [CommRing R] := p1QD R true

private lemma p1AlgForget_eP1 (v : Fin 8) :
    (p1AlgForget R).toAlgebraHom (eP1 (withPin := false) R v) = eP1 (withPin := true) R v :=
  p1ForgetAlgHom_eP1 R v

private lemma p1AlgForget_pA (l : P1Label) (hl : l.isPin = false) :
    (p1AlgForget R).toAlgebraHom (pA (withPin := false) R l hl) = pA (withPin := true) R l hl :=
  p1ForgetAlgHom_pA R l hl

private lemma succRow_forget_f (i : SuccIdx) :
    (p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).f i) = (p1SuccDataU R true).f i := by
  change (p1LocForgetU R).toAlgebraHom ((p1LocUHom R false).toAlgebraHom (eP1 (withPin := false) R i.base)) =
    (p1LocUHom R true).toAlgebraHom (eP1 (withPin := true) R i.base)
  rw [p1LocForgetU_apply_incl, p1AlgForget_eP1]

private lemma succRow_forget_delta (i j : SuccIdx) :
    (p1LocForgetU R).toAlgebraHom ((p1SuccDataU R false).δ i j) = (p1SuccDataU R true).δ i j := by
  change (p1LocForgetU R).toAlgebraHom ((p1LocUHom R false).toAlgebraHom (p1SuccDelta R false i j)) =
    (p1LocUHom R true).toAlgebraHom (p1SuccDelta R true i j)
  rw [p1LocForgetU_apply_incl]; congr 1
  cases i <;> cases j <;> (
    simp only [p1SuccDelta, xP, yP, xQ, yQ, at_, aq0, aq1, aV, map_zero, map_neg, map_mul]
    repeat rw [p1AlgForget_pA])

private def succRow_forgetHom (n : ℕ) :
    (succRow R true n).M →ₗ[R] (succRow R false n).M where
  toFun y := ⟨y.1, fun i ↦ by
    have h := y.2 i
    change (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f i)) (y.1 i) = y.1 i at h
    rw [← succRow_forget_f R i, graphLocU_smul_forget] at h; exact h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def succRow_forgetInv (n : ℕ) :
    (succRow R false n).M →ₗ[R] (succRow R true n).M where
  toFun y := ⟨y.1, fun i ↦ by
    have h := y.2 i
    change (graphLocU R false n).rmodule.smul (op ((p1SuccDataU R false).f i)) (y.1 i) = y.1 i at h
    change (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).f i)) (y.1 i) = y.1 i
    rwa [← succRow_forget_f R i, graphLocU_smul_forget]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma succRow_forgetHom_d (n : ℕ) (y : (succRow R true n).M) :
    succRow_forgetHom R n ((succRow R true n).d y) = (succRow R false n).d (succRow_forgetHom R n y) := by
  induction y using DirectSum.Decomposition.inductionOn (succRow R true n).grading with
  | zero => rw [map_zero, map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | @homogeneous p y =>
    apply Subtype.ext; funext i
    change (TwistRow.dLin (p1SuccDataU R true) (graphLocU R true n) y.1).1 i =
      (TwistRow.dLin (p1SuccDataU R false) (graphLocU R false n) (succRow_forgetHom R n y.1)).1 i
    have hL := TwistRow.dLin_of_mem (T := p1SuccDataU R true) (N := graphLocU R true n) y.2 i
    have hR := TwistRow.dLin_of_mem (T := p1SuccDataU R false) (N := graphLocU R false n)
      (x := succRow_forgetHom R n y.1) (fun j ↦ y.2 j) i
    rw [hL, hR]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (graphLocU R true n).rmodule.smul (op ((p1SuccDataU R true).δ j i)) (y.1.1 j) =
      (graphLocU R false n).rmodule.smul (op ((p1SuccDataU R false).δ j i)) (y.1.1 j)
    rw [← succRow_forget_delta R j i, graphLocU_smul_forget]

private lemma succRow_forgetHom_smul (n : ℕ) (a : (p1Alg R false).A) (y : (succRow R true n).M) :
    succRow_forgetHom R n ((succRow R true n).rmodule.smul (op ((p1AlgForget R).toAlgebraHom a)) y) =
      (succRow R false n).rmodule.smul (op a) (succRow_forgetHom R n y) := by
  apply Subtype.ext; funext i
  change ∑ j, (graphLocU R true n).rmodule.smul
      (op (TwistEnd.val (p1SuccDataU R true) ((p1SuccBaseHom R true (p1SuccNuT R)).toAlgebraHom
        ((p1AlgForget R).toAlgebraHom a)) j i)) (y.1 j) =
    ∑ j, (graphLocU R false n).rmodule.smul
      (op (TwistEnd.val (p1SuccDataU R false) ((p1SuccBaseHom R false (p1SuccNuF R)).toAlgebraHom a) j i))
      (y.1 j)
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : ((p1SuccBaseHom R true (p1SuccNuT R)).toAlgebraHom ((p1AlgForget R).toAlgebraHom a)) =
      p1SuccForgetAlg R ((p1SuccBaseHom R false (p1SuccNuF R)).toAlgebraHom a) :=
    congrArg (fun g ↦ g.toAlgebraHom a) (p1SuccBaseHom_forget R)
  rw [hcomp]
  change (graphLocU R true n).rmodule.smul
      (op ((p1LocForgetU R).toAlgebraHom (TwistEnd.val (p1SuccDataU R false)
        ((p1SuccBaseHom R false (p1SuccNuF R)).toAlgebraHom a) j i))) (y.1 j) = _
  exact graphLocU_smul_forget R n _ _

private lemma succRow_forgetInv_smul (n : ℕ) (a : (p1Alg R false).A) (y : (succRow R false n).M) :
    succRow_forgetInv R n ((succRow R false n).rmodule.smul (op a) y) =
      (succRow R true n).rmodule.smul (op ((p1AlgForget R).toAlgebraHom a)) (succRow_forgetInv R n y) := by
  have h := succRow_forgetHom_smul R n a (succRow_forgetInv R n y)
  exact congrArg (succRow_forgetInv R n) h.symm

private def fAT (n : ℕ) :
    (Σ i j : Fin 8, @Quiver.Hom (Fin 8) (p1DiagQuiver true) i j) →
      (graphMod R true (n + 1)).M →ₗ[R] (succRow R true n).M
  | ⟨i, j, ⟨l, _, hs, ht⟩⟩ =>
    if hl' : l.isPin = false then
      (succRow_forgetInv R n).comp (fAF R n ⟨i, j, ⟨l, Or.inr hl', hs, ht⟩⟩)
    else 0

private def FT (n : ℕ) : DiagHom (p1T R) (graphMod R true (n + 1)) (succRow R true n) 0 :=
  mkDiagHom (p1T R) (graphMod R true (n + 1)) (succRow R true n) 0
    ((succRow_forgetInv R n).comp (sInc R n)) (fAT R n)
    (fun m x hx ↦ by
      have h := sInc_mem R n m x hx; rw [add_zero]
      exact fun i ↦ h i)
    (fun ⟨i, j, ⟨l, hl, hs, ht⟩⟩ m x hx ↦ by
      dsimp only [fAT]
      split_ifs with hl'
      · exact Submodule.add_mem _ (fA0_hasDeg R n ⟨i, j, ⟨l, Or.inr hl', hs, ht⟩⟩ m x hx) (by
          cases l with
          | abv w k => fin_cases w <;> first | exact Submodule.zero_mem _ | exact qNuTerm_mem R n k m x hx
          | _ => exact Submodule.zero_mem _)
      · exact Submodule.zero_mem _)

private lemma vVal_FT (n : ℕ) (x : (graphMod R true (n + 1)).M) :
    vVal (p1T R) (graphMod R true (n + 1)) (succRow R true n) (FT R n) x =
      succRow_forgetInv R n (sInc R n x) :=
  vVal_mkDiagHom (p1T R) (graphMod R true (n + 1)) (succRow R true n) 0 _ _ _ _
    (fun i y ↦ by
      change succRow_forgetInv R n (sInc R n (((graphRaw R (n + 1)).action true (eP1 R i)).unop y)) =
        (succRow R true n).rmodule.smul (op (eP1 R i)) (succRow_forgetInv R n (sInc R n y))
      rw [← p1ForgetAlgHom_eP1 R i, graphRaw_action_forget]
      change succRow_forgetInv R n (sInc R n (gmAct R (eP1 R i) y)) = _
      rw [sInc_idem', succRow_forgetInv_smul]; rfl) x

private lemma aVal_FT_forget (n : ℕ) (a : (p1Alg R false).A) (x : (graphRaw R (n + 1)).Carrier) :
    succRow_forgetHom R n (aVal (p1T R) (graphMod R true (n + 1)) (succRow R true n) (FT R n)
        ((p1AlgForget R).toAlgebraHom a) x) =
      @aVal R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _) (p1QD R false)
        (graphMod R false (n + 1)) (succRow R false n) 0 (FF R n) a x := by
  have hpath : ∀ (i j : Fin 8) (p : @Quiver.Path (Fin 8) (p1DiagQuiver false) i j)
      (z : (graphRaw R (n + 1)).Carrier),
      succRow_forgetHom R n (aVal (p1T R) (graphMod R true (n + 1)) (succRow R true n) (FT R n)
          ((p1AlgForget R).toAlgebraHom (@ofPath R (Fin 8) _ (p1DiagQuiver false) ⟨i, j, p⟩)) z) =
        @aVal R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _) (p1QD R false)
          (graphMod R false (n + 1)) (succRow R false n) 0 (FF R n)
          (@ofPath R (Fin 8) _ (p1DiagQuiver false) ⟨i, j, p⟩) z := by
    intro i j p; induction p with
    | nil =>
      intro z
      rw [← @vertexIdempotent_eq_ofPath R (Fin 8) _ (p1DiagQuiver false) i]
      erw [p1AlgForget_eP1 R i]
      rw [@aVal_vertex R _ 8 (p1DiagQuiver true) (fun _ _ ↦ Classical.decEq _),
          @aVal_vertex R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _), map_zero]
    | @cons b c p e ih =>
      intro z
      rcases e with ⟨l, hl, rfl, rfl⟩
      have hl' : l.isPin = false := hl.resolve_left (by decide)
      have hcons : @ofPath R (Fin 8) _ (p1DiagQuiver false)
            ⟨i, l.tgt, @Quiver.Path.cons (Fin 8) (p1DiagQuiver false) i l.src l.tgt p ⟨l, hl, rfl, rfl⟩⟩ =
          @ofArrow R (Fin 8) _ (p1DiagQuiver false) l.src l.tgt ⟨l, hl, rfl, rfl⟩ *
            @ofPath R (Fin 8) _ (p1DiagQuiver false) ⟨i, l.src, p⟩ := by
        rw [@ofArrow_eq_ofPath R (Fin 8) _ (p1DiagQuiver false),
            @ofPath_mul_ofPath_of_comp R (Fin 8) _ (p1DiagQuiver false)]; rfl
      rw [hcons, map_mul,
          @aVal_mul R _ 8 (p1DiagQuiver true) (fun _ _ ↦ Classical.decEq _),
          @aVal_mul R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _),
          map_add]
      have he : (p1AlgForget R).toAlgebraHom
            (@ofArrow R (Fin 8) _ (p1DiagQuiver false) l.src l.tgt ⟨l, hl, rfl, rfl⟩) =
          pA (withPin := true) R l hl' := p1AlgForget_pA R l hl'
      have hact : (graphMod R true (n + 1)).rmodule.smul
          (op ((p1AlgForget R).toAlgebraHom
            (@ofArrow R (Fin 8) _ (p1DiagQuiver false) l.src l.tgt ⟨l, hl, rfl, rfl⟩))) z =
          (graphMod R false (n + 1)).rmodule.smul
            (op (@ofArrow R (Fin 8) _ (p1DiagQuiver false) l.src l.tgt ⟨l, hl, rfl, rfl⟩)) z :=
        congrArg (fun φ ↦ φ.unop z) (graphRaw_action_forget R (n + 1) _)
      refine congrArg₂ (· + ·) ?_ ?_
      · exact (congrArg (fun u ↦ succRow_forgetHom R n (aVal (p1T R) (graphMod R true (n + 1)) (succRow R true n)
          (FT R n) ((p1AlgForget R).toAlgebraHom (@ofPath R (Fin 8) _ (p1DiagQuiver false) ⟨i, l.src, p⟩)) u)) hact).trans
          (ih _)
      · refine (succRow_forgetHom_smul R n _ _).trans ?_
        congr 1
        rw [he, pA, FT, FF,
            @aVal_mkDiagHom R _ 8 (p1DiagQuiver true) (fun _ _ ↦ Classical.decEq _),
            @aVal_mkDiagHom R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _)]
        dsimp only [fAT, fAF, mkA, P1V.of]
        rw [dite_eq_left hl']
        change succRow_forgetHom R n ((succRow R true n).rmodule.smul (op (eP1 (withPin := true) R l.src)) _) =
          (succRow R false n).rmodule.smul (op (eP1 (withPin := false) R l.src)) _
        rw [← p1AlgForget_eP1 R l.src, succRow_forgetHom_smul]
        congr 1
        change (fAF R n ⟨l.src, l.tgt, ⟨l, Or.inr hl', rfl, rfl⟩⟩)
            ((graphMod R true (n + 1)).rmodule.smul (op (eP1 (withPin := true) R l.tgt)) z) =
          (fAF R n ⟨l.src, l.tgt, ⟨l, Or.inr hl', rfl, rfl⟩⟩)
            ((graphMod R false (n + 1)).rmodule.smul (op (eP1 (withPin := false) R l.tgt)) z)
        exact congrArg _ (by rw [← p1AlgForget_eP1 R l.tgt]; exact congrArg (fun φ ↦ φ.unop z) (graphRaw_action_forget R (n + 1) _))
  let motive : (p1Alg R false).A → Prop := fun b ↦
    succRow_forgetHom R n (aVal (p1T R) (graphMod R true (n + 1)) (succRow R true n) (FT R n)
        ((p1AlgForget R).toAlgebraHom b) x) =
      @aVal R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _) (p1QD R false)
        (graphMod R false (n + 1)) (succRow R false n) 0 (FF R n) b x
  exact @PathAlgebra.induction_linear R (Fin 8) _ (p1DiagQuiver false) motive a
    (by
      dsimp only [motive]
      rw [map_zero,
          @aVal_zero R _ 8 (p1DiagQuiver true) (fun _ _ ↦ Classical.decEq _),
          @aVal_zero R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _), map_zero])
    (fun f g hf hg ↦ by
      dsimp only [motive] at hf hg ⊢
      rw [map_add,
          @aVal_add R _ 8 (p1DiagQuiver true) (fun _ _ ↦ Classical.decEq _),
          @aVal_add R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _),
          map_add, hf, hg])
    (fun s c ↦ by
      dsimp only [motive]
      rcases s with ⟨i, j, p⟩
      rw [@PathAlgebra.single_eq_smul_ofPath R (Fin 8) _ (p1DiagQuiver false) ⟨i, j, p⟩ c,
          map_smul,
          @aVal_smul R _ 8 (p1DiagQuiver true) (fun _ _ ↦ Classical.decEq _),
          @aVal_smul R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _),
          map_smul, hpath i j p x])

private def p1SuccRowQI_true (n : ℕ) :
    (p1QD R true).rightDiagonalResolution (graphMod R true (n + 1)) ⟶ succRow R true n :=
  homOfClosedDiagHom (p1T R) (graphMod R true (n + 1)) (succRow R true n) rfl (FT R n)
    (fun x ↦ by
      rw [vVal_FT]
      have h := succRow_forgetHom_d R n (succRow_forgetInv R n (sInc R n x))
      change succRow_forgetHom R n ((succRow R true n).d (succRow_forgetInv R n (sInc R n x))) =
        (succRow R false n).d (sInc R n x) at h
      rw [sD_sInc] at h
      exact congrArg (succRow_forgetInv R n) h)
    (fun i j e x ↦ by
      rcases e with ⟨l, hl, rfl, rfl⟩
      induction x using DirectSum.Decomposition.inductionOn (graphMod R true (n + 1)).grading with
      | zero => rw [map_zero]
      | add a b ha hb => rw [map_add, ha, hb, add_zero]
      | @homogeneous m x =>
        have hnon : ∀ (l' : P1Label) (hl' : l'.isPin = false),
            aVal (p1T R) (graphMod R true (n + 1)) (succRow R true n)
              (homogeneousMapDifferential (p1T R).algebra (FT R n))
              (pA (withPin := true) R l' hl') x.1 = 0 := fun l' hl' ↦ by
          have hinj : ∀ z : (succRow R true n).M, succRow_forgetHom R n z = 0 → z = 0 :=
            fun z hz ↦ congrArg (succRow_forgetInv R n) hz
          refine hinj _ ?_
          rw [aVal_d' (p1T R) (graphMod R true (n + 1)) (succRow R true n) rfl (FT R n) _ x.2,
            vVal_FT, vVal_FT, show DifferentialGraded.gradedSign R 0 = 1 by simp [DifferentialGraded.gradedSign],
            one_smul, map_add, map_add, map_sub, succRow_forgetHom_d,
            ← p1AlgForget_pA R l' hl', aVal_FT_forget]
          erw [succRow_forgetHom_smul R n (pA R l' hl') (succRow_forgetInv R n (sInc R n x.1))]
          rw [← (p1AlgForget R).map_d, Units.smul_def, map_zsmul, aVal_FT_forget]
          have hact : (graphMod R true (n + 1)).rmodule.smul
              (op ((p1AlgForget R).toAlgebraHom (pA (withPin := false) R l' hl'))) x.1 =
              (graphMod R false (n + 1)).rmodule.smul (op (pA (withPin := false) R l' hl')) x.1 :=
            congrArg (fun φ ↦ φ.unop x.1) (graphRaw_action_forget R (n + 1) _)
          refine (congrArg (fun u ↦ _ + (_ - succRow_forgetHom R n (succRow_forgetInv R n (sInc R n u)) + _)) hact).trans ?_
          have hF := @aVal_d' R _ 8 (p1DiagQuiver false) (fun _ _ ↦ Classical.decEq _) (p1QD R false)
            (graphMod R false (n + 1)) (succRow R false n) 0 m rfl (FF R n) (pA (withPin := false) R l' hl') x.1 x.2
          rw [vVal_FF, vVal_FF, show DifferentialGraded.gradedSign R 0 = 1 by simp [DifferentialGraded.gradedSign],
            one_smul, Units.smul_def] at hF
          exact hF.symm.trans (aVal_gF_pA_all R l' hl' x.1)
        by_cases hl' : l.isPin = false
        · exact hnon l hl'
        · have heta : l = .eta := by cases l <;> simp [P1Label.isPin] at hl' ⊢
          subst heta
          by_cases h0 : m = 0
          · subst h0
            have hinj : ∀ z : (succRow R true n).M, succRow_forgetHom R n z = 0 → z = 0 :=
              fun z hz ↦ congrArg (succRow_forgetInv R n) hz
            refine hinj _ (succRow_d_inj_neg1 R n ?_ ?_)
            · have hm := aVal_ofArrow_hasDeg (p1T R) (graphMod R true (n + 1)) (succRow R true n)
                (homogeneousMapDifferential (p1T R).algebra (FT R n)) ⟨.eta, hl, rfl, rfl⟩ 0 x.1 x.2
              have hm' : aVal (p1T R) (graphMod R true (n + 1)) (succRow R true n)
                  (homogeneousMapDifferential (p1T R).algebra (FT R n)) (ofArrow ⟨.eta, hl, rfl, rfl⟩) x.1 ∈
                  (succRow R true n).grading (-1) := by
                simpa [show (p1T R).degree ⟨.eta, hl, rfl, rfl⟩ = -1 from rfl] using hm
              exact fun i ↦ hm' i
            · rw [← succRow_forgetHom_d, aVal_d_dd (p1T R) (graphMod R true (n + 1)) (succRow R true n)
                rfl (FT R n) (fun z ↦ by
                  rw [vVal_FT]
                  have h := succRow_forgetHom_d R n (succRow_forgetInv R n (sInc R n z))
                  rw [show succRow_forgetHom R n (succRow_forgetInv R n (sInc R n z)) = sInc R n z from rfl,
                    sD_sInc] at h
                  exact congrArg (succRow_forgetInv R n) h) _ x.2]
              have hd : (p1T R).algebra.d (ofArrow ⟨.eta, hl, rfl, rfl⟩) =
                  ag (withPin := true) R - at_ (withPin := true) R := dP1_aEta R
              rw [hd, aVal_sub, hnon .g rfl, hnon .t rfl, sub_self, smul_zero, map_zero]
          · by_cases h1 : m = 1
            · subst h1
              rw [← aVal_ofArrow_target (p1T R) (graphMod R true (n + 1)) (succRow R true n) _ ⟨.eta, hl, rfl, rfl⟩ x.1]
              have hz : (graphMod R true (n + 1)).rmodule.smul
                  (op (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) 4)) x.1 = 0 := by
                change ((graphRaw R (n + 1)).action true (vertexIdempotent R 4)).unop x.1 = 0
                rw [(graphRaw R (n + 1)).action_vertexIdempotent true 4]
                funext w; by_cases hw : w = 4
                · subst hw; simp [P1ZeroDiffRaw.projV, P1V.toFin]; exact Prod.ext (x.2 4) (funext fun j ↦ Fin.elim0 j)
                · simp [P1ZeroDiffRaw.projV, P1V.toFin, hw]
              change aVal (p1T R) (graphMod R true (n + 1)) (succRow R true n)
                (homogeneousMapDifferential (p1T R).algebra (FT R n)) (ofArrow ⟨.eta, hl, rfl, rfl⟩)
                ((graphMod R true (n + 1)).rmodule.smul
                  (op (@vertexIdempotent R (Fin 8) _ (p1DiagQuiver true) 4)) x.1) = 0
              rw [hz, map_zero]
            · rw [graphMod_eq_zero_of_ne R h0 h1 x.2, map_zero])

private lemma p1SuccRowQI_true_qi (n : ℕ) :
    QuasiIso ((forgetToCochainComplex (p1Alg R true)).map (p1SuccRowQI_true R n)) :=
  quasiIso_of_vVal_sdr (p1T R) (graphMod R true (n + 1)) (succRow R true n) rfl
    (p1SuccRowQI_true R n)
    ((sProj R n).comp (succRow_forgetHom R n))
    ((succRow_forgetInv R n).comp ((sHom R n).comp (succRow_forgetHom R n)))
    (fun m y hy ↦ sProj_mem R n m _ (fun i ↦ hy i))
    (fun m y hy ↦ sHom_mem R n m _ (fun i ↦ hy i))
    (fun x ↦ by
      change sProj R n (succRow_forgetHom R n (vVal _ _ _ (FT R n) x)) = x
      rw [vVal_FT]; exact sProj_sInc R n x)
    (fun y ↦ by
      change sProj R n (succRow_forgetHom R n ((succRow R true n).d y)) = 0
      rw [succRow_forgetHom_d]; exact sProj_sD R n _)
    (fun y ↦ by
      have hinj : ∀ z : (succRow R true n).M, succRow_forgetHom R n z = 0 → z = 0 :=
        fun z hz ↦ congrArg (succRow_forgetInv R n) hz
      apply sub_eq_zero.mp; apply hinj
      change succRow_forgetHom R n (vVal _ _ _ (FT R n) (sProj R n (succRow_forgetHom R n y)) +
        (succRow R true n).d (succRow_forgetInv R n (sHom R n (succRow_forgetHom R n y))) +
        succRow_forgetInv R n (sHom R n (succRow_forgetHom R n ((succRow R true n).d y))) - y) = 0
      rw [vVal_FT, map_sub, map_add, map_add, succRow_forgetHom_d, succRow_forgetHom_d]
      change sInc R n (sProj R n (succRow_forgetHom R n y)) +
        (succRow R false n).d (sHom R n (succRow_forgetHom R n y)) +
        sHom R n ((succRow R false n).d (succRow_forgetHom R n y)) - succRow_forgetHom R n y = 0
      rw [sInc_sProj_add_htpy, sub_self])

end SuccMapPin

end SuccMapFalse

/-! ## Section 7: Public strict quasi-isomorphism and derived-category advance theorems -/

section PublicExports

set_option backward.isDefEq.respectTransparency false

variable (R : Type) [CommRing R]

/-- Small diagonal resolution of `graphMod R withPin (n + 1)` over `p1Alg R withPin`. -/
def p1SuccGraphRes (withPin : Bool) (n : ℕ) :
    DifferentialGradedModule.{0, 0, 0} (p1Alg R withPin) :=
  @QuiverDGData.rightDiagonalResolution R _ 8 (p1DiagQuiver withPin)
    (fun _ _ ↦ Classical.decEq _) (p1QD R withPin) (graphMod R withPin (n + 1))

/-- Canonical augmentation `p1SuccGraphRes R withPin n ⟶ graphMod R withPin (n + 1)`. -/
def p1SuccGraphAug (withPin : Bool) (n : ℕ) :
    p1SuccGraphRes R withPin n ⟶ graphMod R withPin (n + 1) :=
  @QuiverDGData.rightDiagonalAugmentation R _ 8 (p1DiagQuiver withPin)
    (fun _ _ ↦ Classical.decEq _) (p1QD R withPin) (graphMod R withPin (n + 1))

theorem p1SuccGraphAug_quasiIso (withPin : Bool) (n : ℕ) :
    QuasiIso ((forgetToCochainComplex (p1Alg R withPin)).map (p1SuccGraphAug R withPin n)) :=
  @QuiverDGData.rightDiagonalAugmentation_quasiIso R _ 8 (p1DiagQuiver withPin)
    (fun _ _ ↦ Classical.decEq _) (p1QD R withPin) (graphMod R withPin (n + 1))

instance p1SuccGraphAug_isIso (withPin : Bool) (n : ℕ) :
    IsIso ((toDerivedCategory' (p1Alg R withPin)).map (p1SuccGraphAug R withPin n)) :=
  isIso_q_map_toHomotopyCategory_map (p1SuccGraphAug R withPin n)
    (p1SuccGraphAug_quasiIso R withPin n)

/-- Existence of a strict right DG `p1Alg R withPin`-module quasi-isomorphism from
`p1SuccGraphRes R withPin n` to `(homPresentation (p1SuccBaseBim R withPin) (graphLocU R withPin n)).module`. -/
theorem exists_p1SuccGraphQI (withPin : Bool) (n : ℕ) :
    ∃ f : p1SuccGraphRes R withPin n ⟶
        (homPresentation (p1SuccBaseBim R withPin) (graphLocU R withPin n)).module,
      QuasiIso ((forgetToCochainComplex (p1Alg R withPin)).map f) := by
  let e := TwistRow.homIso (p1SuccDataU R withPin) (graphLocU R withPin n)
    (p1SuccBaseHom R withPin (p1SuccNu R withPin)) (graphLocU_d R withPin n)
  cases withPin with
  | false =>
    refine ⟨p1SuccRowQI_false R n ≫ e.hom, ?_⟩
    rw [Functor.map_comp]
    haveI : QuasiIso ((forgetToCochainComplex (p1Alg R false)).map (p1SuccRowQI_false R n)) :=
      p1SuccRowQI_false_qi R n
    exact quasiIso_comp _ _
  | true =>
    refine ⟨p1SuccRowQI_true R n ≫ e.hom, ?_⟩
    rw [Functor.map_comp]
    haveI : QuasiIso ((forgetToCochainComplex (p1Alg R true)).map (p1SuccRowQI_true R n)) :=
      p1SuccRowQI_true_qi R n
    exact quasiIso_comp _ _

/-- Strict right DG `p1Alg R withPin`-module quasi-isomorphism
`p1SuccGraphRes R withPin n ⟶ (homPresentation (p1SuccBaseBim R withPin) (graphLocU R withPin n)).module`. -/
def p1SuccGraphQI (withPin : Bool) (n : ℕ) :
    p1SuccGraphRes R withPin n ⟶
      (homPresentation (p1SuccBaseBim R withPin) (graphLocU R withPin n)).module :=
  (exists_p1SuccGraphQI R withPin n).choose

theorem p1SuccGraphQI_quasiIso (withPin : Bool) (n : ℕ) :
    QuasiIso ((forgetToCochainComplex (p1Alg R withPin)).map (p1SuccGraphQI R withPin n)) :=
  (exists_p1SuccGraphQI R withPin n).choose_spec

instance p1SuccGraphQI_isIso (withPin : Bool) (n : ℕ) :
    IsIso ((toDerivedCategory' (p1Alg R withPin)).map (p1SuccGraphQI R withPin n)) :=
  isIso_q_map_toHomotopyCategory_map (p1SuccGraphQI R withPin n)
    (p1SuccGraphQI_quasiIso R withPin n)

/-- Graph-module advance (Lemma 3.8): restricting `rHomD (p1SuccBim R withPin)` applied to
`graphLocU R withPin n` along `p1LocVHom R withPin` recovers `graphMod R withPin (n + 1)` in the
derived category `D(p1Alg R withPin)`. -/
theorem p1Succ_rHom_graphLocU_iso (withPin : Bool) (n : ℕ) :
    Nonempty ((derivedRestriction (p1LocVHom R withPin)).obj
        ((rHomD (p1SuccBim R withPin)).obj
          ((toDerivedCategory' (p1LocU R withPin)).obj (graphLocU R withPin n))) ≅
      (toDerivedCategory' (p1Alg R withPin)).obj (graphMod R withPin (n + 1))) := by
  let F := p1SuccBaseBim R withPin
  let M := p1SuccBim R withPin
  let ψ := p1LocVHom R withPin
  have hFM_lact : ∀ (a : (p1Alg R withPin).A) (y : M.rightModule.M),
      (Iso.refl M.rightModule).hom.toFun (lact M (ψ.toAlgebraHom a) y) =
        lact F a ((Iso.refl M.rightModule).hom.toFun y) := fun a y ↦ by
    change leftActionTotal (p1LocV R withPin) (p1LocU R withPin) M.rightModule M.leftAction.val
        (ψ.toAlgebraHom a) y =
      leftActionTotal (p1Alg R withPin) (p1LocU R withPin) F.rightModule F.leftAction.val a y
    induction a using DirectSum.Decomposition.inductionOn (p1Alg R withPin).grading with
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply]; exact congrArg₂ (· + ·) h₁ h₂
    | @homogeneous m a =>
      rw [leftActionTotal_apply (p1LocV R withPin) (p1LocU R withPin) M.rightModule M.leftAction.val m
            ⟨ψ.toAlgebraHom a.1, ψ.map_grading m _ a.2⟩,
          leftActionTotal_apply (p1Alg R withPin) (p1LocU R withPin) F.rightModule F.leftAction.val m a]
      induction y using DirectSum.Decomposition.inductionOn M.rightModule.grading with
      | zero => rw [map_zero]; exact (map_zero _).symm
      | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂]; exact (map_add _ y₁ y₂).symm
      | @homogeneous p y =>
        rw [DifferentialGradedModule.totalizeCochain_apply]
        have hR : (totalizeCochain (p1LocU R withPin) F.rightModule m (F.leftAction.val.action m a)) y.1 =
            (F.rightModule.grading (p + m)).subtype
              (((F.leftAction.val.action m a).v p (p + m) rfl).hom y) := by
          erw [DifferentialGradedModule.totalizeCochain_apply]
        rw [hR]
        have h1 : ((show M.rightModule.grading (p + m) from
            (M.leftAction.val.action m ⟨ψ.toAlgebraHom a.1, ψ.map_grading m _ a.2⟩).v p (p + m) rfl y) :
            M.rightModule.M) = TwistEnd.mulVec (p1SuccDataU R withPin)
              (((p1SuccHom R withPin).comp ψ).toAlgebraHom a.1) y.1 := by
          dsimp only [M, p1SuccBim, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        have h2 : ((show F.rightModule.grading (p + m) from
            (F.leftAction.val.action m a).v p (p + m) rfl y) :
            F.rightModule.M) = TwistEnd.mulVec (p1SuccDataU R withPin)
              ((p1SuccBaseHom R withPin (p1SuccNu R withPin)).toAlgebraHom a.1) y.1 := by
          dsimp only [F, p1SuccBaseBim, TwistEnd.bimodule]; erw [bimoduleOfAction_action]; rfl
        rw [p1SuccHom_comp_incl] at h1
        exact h1.trans h2.symm
  let eRestrict := (colHomRestrictIso ψ F M (Iso.refl M.rightModule) hFM_lact).app
    ((toDerivedCategory' (p1LocU R withPin)).obj (graphLocU R withPin n))
  have hp := TwistCol.leftOrthogonal (p1SuccDataU R withPin) SuccIdx.wt (p1SuccDataU_wt R withPin)
  let eHom : (toDerivedCategory' (p1Alg R withPin)).obj
        (homPresentation F (graphLocU R withPin n)).module ≅
      (rHomD F).obj ((toDerivedCategory' (p1LocU R withPin)).obj (graphLocU R withPin n)) :=
    (quasiIsomorphisms' (p1Alg R withPin)).Q.mapIso
        ((homHomotopyDescent F.rightModule F.leftAction).symm.app (graphLocU R withPin n)) ≪≫
      (DerivedHomData.comparisonNatIso (p1Alg R withPin) (p1LocU R withPin) F.rightModule F.leftAction
        (derivedHomData (p1Alg R withPin) (p1LocU R withPin) F.rightModule F.leftAction)
        (fun X ↦ bijective_q_map_of_leftOrthogonal hp X)).app
          ((toHomotopyCategory (p1LocU R withPin)).obj (graphLocU R withPin n))
  let eQI := asIso ((toDerivedCategory' (p1Alg R withPin)).map (p1SuccGraphQI R withPin n))
  let eAug := asIso ((toDerivedCategory' (p1Alg R withPin)).map (p1SuccGraphAug R withPin n))
  exact ⟨eRestrict.symm ≪≫ eHom.symm ≪≫ eQI.symm ≪≫ eAug⟩

/-- Graph-module advance for any `X : derivedCategory' (p1LocU R withPin)` whose restriction along
`p1LocUHom R withPin` is isomorphic to `graphMod R withPin n`. -/
theorem p1Succ_rHom_graph_iso (withPin : Bool) (n : ℕ)
    (X : derivedCategory' (p1LocU R withPin))
    (hX : (derivedRestriction (p1LocUHom R withPin)).obj X ≅
      (toDerivedCategory' (p1Alg R withPin)).obj (graphMod R withPin n)) :
    Nonempty ((derivedRestriction (p1LocVHom R withPin)).obj ((rHomD (p1SuccBim R withPin)).obj X) ≅
      (toDerivedCategory' (p1Alg R withPin)).obj (graphMod R withPin (n + 1))) := by
  obtain ⟨_, _⟩ := (isHomologicalEpi_iff_fullyFaithful (p1LocUHom R withPin)).mp
    (p1LocUHom_compactLocalization R withPin).epi
  let eLift : X ≅ (toDerivedCategory' (p1LocU R withPin)).obj (graphLocU R withPin n) :=
    (derivedRestriction (p1LocUHom R withPin)).preimageIso
      (hX ≪≫ ((toDerivedCategory' (p1Alg R withPin)).mapIso (graphLocU_restrictIso R withPin n)).symm ≪≫
        (derivedRestrictionObjIso (p1LocUHom R withPin) (graphLocU R withPin n)).symm)
  obtain ⟨eAdv⟩ := p1Succ_rHom_graphLocU_iso R withPin n
  exact ⟨(derivedRestriction (p1LocVHom R withPin)).mapIso
    ((rHomD (p1SuccBim R withPin)).mapIso eLift) ≪≫ eAdv⟩

end PublicExports

end IntegralARC.ProjectiveLine
