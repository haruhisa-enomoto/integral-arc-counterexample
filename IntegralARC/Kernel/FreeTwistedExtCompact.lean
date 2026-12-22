/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Kernel.FreeTwistedExtProj

/-! # Compact localization preservation for twisted free extensions `freeExtDGA`

Let `C : FiniteDirectedDGA R`, let `S` be a DG `R`-algebra equipped with a homogeneous vertex-cut
`R`-basis `BS : GradedVertexBasis S n β` such that `S` is homotopically projective over the ground
ring `R` (`hS_kproj`), and let `φ : C.toDGA.Hom S` preserve vertex idempotents. Given finite
strictly weighted extension data `F_C : FreeExtData C.toDGA C.idem ι` with weight `wt : ι → ℕ` and
square-zero vanishing `C.idem (F_C.vR i) * c * C.idem (F_C.vL j) = 0`, let `B_dga` be the twisted
square-zero extension of `C.toDGA` by `F_C`, `T := freeExtDGA BS (F_C.push φ hφ_idem)`, and
`ψ : B_dga.Hom T := sqzToFreeExt …`.

Sections 1–2 (ground-projectivity and `leftOrthogonal_restrictScalars_freeExt`) live in
`IntegralARC.Kernel.FreeTwistedExtProj`.

Note on `hS_kproj`: over a general commutative ring `R`, having an unbounded homogeneous `R`-basis
does not imply homotopical projectivity over `R` (e.g. for `R = ℤ/4ℤ`, `C = R × R`,
`S = (R ⊕ V) × (R ⊕ V)` with `V = (… → R --2--> R --2--> R → …)` acyclic, `φ : C → S` is a
quasi-isomorphism while `T ⊗ᴸ_B T` strictly gains `H^0(V ⊗_R V) ≠ 0` over `T`). The condition
`hS_kproj` holds for every `FiniteDirectedDGA`, every `fdDrinAlg` of a `FiniteDirectedDGA`, every
bounded-above `GradedVertexBasis`, every iterated `freeExtDGA`, and is preserved by `oppAlgebra`.

Main results:
1. `sqzToFreeExt_isHomologicalEpi`: `ψ` is a homological epimorphism when `φ` is.
2. `exists_derivedRestriction_sqzToFreeExt_iso_of_restrict`: any `Y` in `D(B_dga)` whose
   restriction to `C` lies in the essential image of `derivedRestriction φ` lies in the essential
   image of `derivedRestriction ψ`.
3. `sqzToFreeExt_compactLocalization`: `CompactLocalization ψ` when `CompactLocalization φ`.
4. `sqzToFreeExt_compactLocalization_opp` (in `IntegralARC.Kernel.FreeTwistedExtCompactOpp`):
   `CompactLocalization (oppHom ψ)` when `CompactLocalization (oppHom φ)`.
-/

@[expose] public noncomputable section

namespace IntegralARC.Kernel

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Line
open scoped BigOperators DirectSum TensorProduct

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

set_option backward.isDefEq.respectTransparency false

/-! ## Section 3: Two-term resolutions for `twistedSqzDGA` and `freeExtDGA` -/

section TwistedResolutions

variable {R : Type} [CommRing R]

lemma kProj_of_iso {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (e : M ≅ N) (hM : kProj A M) : kProj A N :=
  (acyclic' A).leftOrthogonal.prop_of_iso ((toHomotopyCategory A).mapIso e) hM

lemma kProj_of_rightSplitSES {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L Q : DifferentialGradedModule.{0, 0, 0} A} (f : K ⟶ L) (g : L ⟶ Q)
    (sK : L.M →ₗ[A.Aᵐᵒᵖ] K.M) (sQ : Q.M →ₗ[A.Aᵐᵒᵖ] L.M)
    (hsK_m : ∀ n l, l ∈ L.grading n → sK l ∈ K.grading n)
    (hsQ_m : ∀ n q, q ∈ Q.grading n → sQ q ∈ L.grading n)
    (hsKf : ∀ k, sK (f.toFun k) = k) (hgsQ : ∀ q, g.toFun (sQ q) = q)
    (htot : ∀ l, f.toFun (sK l) + sQ (g.toFun l) = l)
    (hK : kProj A K) (hQ : kProj A Q) : kProj A L := by
  refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN φ ↦ ?_
  obtain ⟨HK, hHK_m, hHK_e⟩ := (General.isNullHomotopic_iff_homotopic_zero (f ≫ φ)).mpr
    ((General.leftOrthogonal_acyclic_iff _).1 hK N hN (f ≫ φ))
  let H₁ : L.M →ₗ[A.Aᵐᵒᵖ] N.M := HK.comp sK
  have hH₁_m : ∀ n l, l ∈ L.grading n → H₁ l ∈ N.grading (n - 1) :=
    fun n l hl ↦ hHK_m n (sK l) (hsK_m n l hl)
  have hH₁_R : ∀ (r : R) (l : L.M), H₁ (r • l) = r • H₁ l := fun r l ↦ by
    have := H₁.map_smul (op (algebraMap R A.A r)) l; simpa [op_algebraMap_smul] using this
  let φ'L : L.M →ₗ[R] N.M :=
    { toFun := fun l ↦ φ.toFun l - (N.d (H₁ l) + H₁ (L.d l))
      map_add' := fun x y ↦ by simp only [map_add]; abel
      map_smul' := fun r x ↦ by simp only [map_smul, hH₁_R, RingHom.id_apply, smul_add, smul_sub] }
  have hφ'_smul : ∀ (l : L.M) (a : A.A), φ'L (op a • l) = op a • φ'L l := by
    intro l a
    induction l using DirectSum.Decomposition.inductionOn L.grading with
    | zero => simp [φ'L]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
    | @homogeneous p l =>
    induction a using DirectSum.Decomposition.inductionOn A.grading with
    | zero => simp [φ'L, MulOpposite.op_zero]
    | add x y hx hy => simp only [MulOpposite.op_add, add_smul, map_add, hx, hy]
    | @homogeneous q a =>
      simp only [φ'L, LinearMap.coe_mk, AddHom.coe_mk, φ.map_smul, H₁.map_smul,
        L.leibniz p q l.1 a.1 l.2 a.2, N.leibniz (p - 1) q (H₁ l.1) a.1 (hH₁_m p l.1 l.2) a.2,
        map_add, show ∀ (c : ℤ) (x : L.M), H₁ (c • x) = c • H₁ x from
          fun c x ↦ map_zsmul H₁.toAddMonoidHom c x,
        fte_negOnePow_sub_one, neg_smul, smul_sub, smul_add]
      abel
  have hφ'_mem : ∀ n l, l ∈ L.grading n → φ'L l ∈ N.grading n := fun n l hl ↦
    Submodule.sub_mem _ (φ.map_grading n l hl) (Submodule.add_mem _
      (N.mem_grading_congr (by omega) (N.d_mem _ _ (hH₁_m n l hl)))
      (N.mem_grading_congr (by omega) (hH₁_m _ _ (L.d_mem n l hl))))
  have hφd : ∀ l, φ.toFun (L.d l) = N.d (φ.toFun l) := fun l ↦ LinearMap.congr_fun φ.map_d l
  have hgd : ∀ l, g.toFun (L.d l) = Q.d (g.toFun l) := fun l ↦ LinearMap.congr_fun g.map_d l
  have hφ'_d : ∀ l, φ'L (L.d l) = N.d (φ'L l) := fun l ↦ by
    simp only [φ'L, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_add, hφd l,
      show L.d (L.d l) = 0 from LinearMap.congr_fun L.d_comp_d l,
      show N.d (N.d (H₁ l)) = 0 from LinearMap.congr_fun N.d_comp_d _, map_zero, add_zero, zero_add]
  have hφ'_f : ∀ k, φ'L (f.toFun k) = 0 := fun k ↦ by
    have hfd : L.d (f.toFun k) = f.toFun (K.d k) := (LinearMap.congr_fun f.map_d k).symm
    change φ.toFun (f.toFun k) - (N.d (HK (sK (f.toFun k))) + HK (sK (L.d (f.toFun k)))) = 0
    rw [hfd, hsKf, hsKf]; exact sub_eq_zero.mpr (hHK_e k)
  let ψ : Q ⟶ N :=
    { toFun :=
        { toFun := fun q ↦ φ'L (sQ q)
          map_add' := fun x y ↦ by simp only [map_add]
          map_smul' := fun r q ↦ by
            have := sQ.map_smul (op (algebraMap R A.A r)) q
            rw [op_algebraMap_smul, op_algebraMap_smul] at this
            rw [show RingHom.id R r = r from rfl, ← map_smul, ← this] }
      map_smul := fun q a ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk, sQ.map_smul, hφ'_smul]
      map_grading := fun n q hq ↦ hφ'_mem n _ (hsQ_m n q hq)
      map_d := LinearMap.ext fun q ↦ by
        change φ'L (sQ (Q.d q)) = N.d (φ'L (sQ q))
        have h1 := congrArg φ'L (htot (L.d (sQ q)))
        rw [map_add, hφ'_f, zero_add, hgd, hgsQ] at h1
        rw [h1, hφ'_d] }
  obtain ⟨HQ, hHQ_m, hHQ_e⟩ := (General.isNullHomotopic_iff_homotopic_zero ψ).mpr
    ((General.leftOrthogonal_acyclic_iff _).1 hQ N hN ψ)
  let gA : L.M →ₗ[A.Aᵐᵒᵖ] Q.M :=
    { toFun := g.toFun, map_add' := g.toFun.map_add, map_smul' := fun a l ↦ g.map_smul l a.unop }
  refine (General.isNullHomotopic_iff_homotopic_zero φ).mp
    ⟨H₁ + HQ.comp gA, fun n l hl ↦ Submodule.add_mem _ (hH₁_m n l hl)
      (hHQ_m n _ (g.map_grading n l hl)), fun l ↦ ?_⟩
  have h1 := hHQ_e (g.toFun l)
  have h2 := congrArg φ'L (htot l)
  rw [map_add, hφ'_f, zero_add] at h2
  change φ.toFun l = N.d (H₁ l + HQ (g.toFun l)) + (H₁ (L.d l) + HQ (g.toFun (L.d l)))
  rw [map_add, hgd l]
  change φ'L (sQ (g.toFun l)) = N.d (HQ (g.toFun l)) + HQ (Q.d (g.toFun l)) at h1
  rw [h2] at h1
  change φ.toFun l - (N.d (H₁ l) + H₁ (L.d l)) = _ at h1
  rw [show N.d (H₁ l) + N.d (HQ (g.toFun l)) + (H₁ (L.d l) + HQ (Q.d (g.toFun l))) =
      (N.d (H₁ l) + H₁ (L.d l)) + (N.d (HQ (g.toFun l)) + HQ (Q.d (g.toFun l))) by abel, ← h1]; abel

lemma acyclic_of_gradedSplitSES {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L Q : DifferentialGradedModule.{0, 0, 0} A} (f : K ⟶ L) (g : L ⟶ Q)
    (sK : L.M →ₗ[R] K.M) (sQ : Q.M →ₗ[R] L.M)
    (hsK_m : ∀ n l, l ∈ L.grading n → sK l ∈ K.grading n)
    (hsQ_m : ∀ n q, q ∈ Q.grading n → sQ q ∈ L.grading n)
    (hsKf : ∀ k, sK (f.toFun k) = k) (hgsQ : ∀ q, g.toFun (sQ q) = q)
    (htot : ∀ l, f.toFun (sK l) + sQ (g.toFun l) = l)
    (hK : ∀ n k, k ∈ K.grading (n + 1) → K.d k = 0 → ∃ k₀ ∈ K.grading n, K.d k₀ = k)
    (hQ : ∀ n q, q ∈ Q.grading (n + 1) → Q.d q = 0 → ∃ q₀ ∈ Q.grading n, Q.d q₀ = q) :
    ∀ n l, l ∈ L.grading (n + 1) → L.d l = 0 → ∃ l₀ ∈ L.grading n, L.d l₀ = l := by
  intro n l hl hdl
  have hfd : ∀ k, f.toFun (K.d k) = L.d (f.toFun k) := fun k ↦ LinearMap.congr_fun f.map_d k
  have hgd : ∀ x, g.toFun (L.d x) = Q.d (g.toFun x) := fun x ↦ LinearMap.congr_fun g.map_d x
  have hdg : Q.d (g.toFun l) = 0 := by rw [← hgd l, hdl, map_zero]
  obtain ⟨q₀, hq₀m, hq₀d⟩ := hQ n _ (g.map_grading _ l hl) hdg
  let l' := l - L.d (sQ q₀)
  have hgl' : g.toFun l' = 0 := by
    simp only [l', map_sub, hgd, hgsQ, hq₀d, sub_self]
  let k := sK l'
  have hfk : f.toFun k = l' := by have := htot l'; rwa [hgl', map_zero, add_zero] at this
  have hdk : K.d k = 0 := by
    have h1 : f.toFun (K.d k) = L.d l' := (hfd k).trans (congrArg L.d hfk)
    have hdl' : L.d l' = 0 := by
      simp only [l', map_sub, hdl, show L.d (L.d (sQ q₀)) = 0 from
        LinearMap.congr_fun L.d_comp_d _, sub_self]
    rw [← hsKf (K.d k), h1, hdl', map_zero]
  obtain ⟨k₀, hk₀m, hk₀d⟩ := hK n k (hsK_m _ _ (Submodule.sub_mem _ hl (L.d_mem _ _ (hsQ_m _ _ hq₀m)))) hdk
  refine ⟨sQ q₀ + f.toFun k₀, Submodule.add_mem _ (hsQ_m _ _ hq₀m) (f.map_grading _ _ hk₀m), ?_⟩
  rw [map_add, ← hfd k₀, hk₀d, hfk]; simp only [l']; abel

lemma acyclic_of_retract {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (i : M ⟶ N) (r : N ⟶ M)
    (hri : ∀ m, r.toFun (i.toFun m) = m)
    (hN : ∀ n x, x ∈ N.grading (n + 1) → N.d x = 0 → ∃ y ∈ N.grading n, N.d y = x) :
    ∀ n m, m ∈ M.grading (n + 1) → M.d m = 0 → ∃ m₀ ∈ M.grading n, M.d m₀ = m := by
  intro n m hm hdm
  have hid : i.toFun (M.d m) = N.d (i.toFun m) := LinearMap.congr_fun i.map_d m
  obtain ⟨y, hym, hyd⟩ := hN n _ (i.map_grading _ _ hm) (by rw [← hid, hdm, map_zero])
  have hrd : r.toFun (N.d y) = M.d (r.toFun y) := LinearMap.congr_fun r.map_d y
  exact ⟨r.toFun y, r.map_grading _ _ hym, by rw [← hrd, hyd, hri]⟩

/-- The twisted square-zero extension DGA matching the exact source of `sqzToFreeExt`. -/
abbrev twistedSqzDGA {C : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {idemC : Fin n → C.A}
    {ι : Type} [Fintype ι] [DecidableEq ι] (F_C : FreeExtData C idemC ι)
    (d : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)))
    (hd_sq : d.comp d = 0)
    (hd_mem : ∀ m x, x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K)) m →
      d x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K)) (m + 1))
    (hd_leib : ∀ m p x y,
      x ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K)) m →
      y ∈ SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K)) p →
      d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y)) :
    DifferentialGradedAlgebra.{0, 0} R where
  A := SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))
  grading := SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K))
  d := d
  d_comp_d := hd_sq
  d_mem := hd_mem
  leibniz := hd_leib

/-- Canonical inclusion `C → twistedSqzDGA`. -/
def twistedSqzIncl {C : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {idemC : Fin n → C.A}
    {ι : Type} [Fintype ι] [DecidableEq ι] (F_C : FreeExtData C idemC ι)
    (d : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)))
    (hd_fst : ∀ x, (d x).fst =
      C.d x.fst + ∑ i, envAct C (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
    (hd_sq : d.comp d = 0) (hd_mem hd_leib) :
    C.Hom (twistedSqzDGA F_C d hd_sq hd_mem hd_leib) where
  toAlgebraHom :=
    { toFun := fun c ↦ ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ SquareZeroExtCarrier.ext rfl (by
        simp [SquareZeroExtCarrier.mul_snd, SquareZeroExtCarrier.leftAct_zero_right])
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ SquareZeroExtCarrier.ext (by simp [Algebra.algebraMap_eq_smul_one])
        (by simp [Algebra.algebraMap_eq_smul_one]) }
  map_grading _ _ hc := ⟨hc, Submodule.zero_mem _⟩
  map_d c := SquareZeroExtCarrier.ext (by
      have h0 : ∀ i, TwistCol.ent F_C.K
          (0 : (bimOf (TwistCol.module F_C.K)).rightModule.M) i = 0 := fun _ ↦ rfl
      simp [hd_fst, h0, map_zero])
    (by simp [hd_snd, map_zero])

lemma sqz_gen_left {C : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {idemC : Fin n → C.A}
    (hC_m : ∀ v, idemC v ∈ C.grading 0) (hC_i : ∀ v, idemC v * idemC v = idemC v)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C idemC ι) (i : ι) :
    (⟨idemC (F_C.vL i), 0⟩ : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))) *
      ⟨0, TwistCol.gen F_C.K i⟩ = ⟨0, TwistCol.gen F_C.K i⟩ := by
  apply SquareZeroExtCarrier.ext (mul_zero _)
  change SquareZeroExtCarrier.leftAct (idemC (F_C.vL i)) (TwistCol.gen F_C.K i) +
    op (0 : C.A) • (0 : (bimOf (TwistCol.module F_C.K)).rightModule.M) = _
  rw [smul_zero, add_zero]
  let J := bimOf (TwistCol.module F_C.K)
  have hL : SquareZeroExtCarrier.leftAct (J := J) (idemC (F_C.vL i)) (TwistCol.gen F_C.K i) =
      leftActionTotal C C J.rightModule J.leftAction.val (idemC (F_C.vL i))
        (TwistCol.gen F_C.K i) := rfl
  rw [show SquareZeroExtCarrier.leftAct (idemC (F_C.vL i)) (TwistCol.gen F_C.K i) =
      SquareZeroExtCarrier.leftAct (J := J) (idemC (F_C.vL i)) (TwistCol.gen F_C.K i) from rfl, hL]
  erw [bimOf_leftAction (TwistCol.module F_C.K) ⟨_, hC_m _⟩ ((TwistCol.basis F_C.K).gen_mem i)]
  rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
  apply TwistCol.ent_ext; funext j
  change TwistCol.ent F_C.K (TwistCol.gen F_C.K i) j * Env.pt C (idemC (F_C.vL i)) 1 = _
  rw [TwistCol.ent_gen]
  by_cases h : j = i
  · subst h; rw [Pi.single_eq_same, F_C.f_eq, Env.pt_mul_of_zero C (hC_m _) (hC_m _), mul_one,
      hC_i]
  · simp [Pi.single_eq_of_ne h]

lemma sqz_gen_right {C : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {idemC : Fin n → C.A}
    (hC_m : ∀ v, idemC v ∈ C.grading 0) (hC_i : ∀ v, idemC v * idemC v = idemC v)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C idemC ι) (i : ι) :
    (⟨0, TwistCol.gen F_C.K i⟩ : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))) *
      ⟨idemC (F_C.vR i), 0⟩ = ⟨0, TwistCol.gen F_C.K i⟩ := by
  apply SquareZeroExtCarrier.ext (zero_mul _)
  let J := bimOf (TwistCol.module F_C.K)
  let _ := J.rightModule.rmodule
  change SquareZeroExtCarrier.leftAct (J := J) (0 : C.A) 0 +
    op (idemC (F_C.vR i)) • (show J.rightModule.M from TwistCol.gen F_C.K i) = _
  rw [SquareZeroExtCarrier.leftAct_zero_left, zero_add]
  apply TwistCol.ent_ext; funext j
  have hr : TwistCol.ent F_C.K (rightMulLin (bimOf (TwistCol.module F_C.K)).rightModule
      (idemC (F_C.vR i)) (TwistCol.gen F_C.K i)) j =
      TwistCol.ent F_C.K (TwistCol.gen F_C.K i) j * Env.pt C 1 (idemC (F_C.vR i)) := by
    rw [bimOf_rightMul (TwistCol.module F_C.K)]; rfl
  exact hr.trans (by
    rw [TwistCol.ent_gen]
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same, F_C.f_eq, Env.pt_mul_of_zero C (hC_m _) (hC_m _), one_mul, hC_i]
    · simp [Pi.single_eq_of_ne h])

lemma sqz_idem_vR_mul_snd {C : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {idemC : Fin n → C.A}
    (hC_m : ∀ v, idemC v ∈ C.grading 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C idemC ι)
    (hsq : ∀ i j (c : C.A), idemC (F_C.vR i) * c * idemC (F_C.vL j) = 0)
    (i : ι) (k : (bimOf (TwistCol.module F_C.K)).rightModule.M) :
    (⟨idemC (F_C.vR i), 0⟩ : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))) * ⟨0, k⟩ = 0 := by
  apply SquareZeroExtCarrier.ext (mul_zero _)
  change SquareZeroExtCarrier.leftAct (idemC (F_C.vR i)) k +
    op (0 : C.A) • (0 : (bimOf (TwistCol.module F_C.K)).rightModule.M) = 0
  rw [smul_zero, add_zero]
  induction k using DirectSum.Decomposition.inductionOn
      (bimOf (TwistCol.module F_C.K)).rightModule.grading with
  | zero => exact SquareZeroExtCarrier.leftAct_zero_right _
  | add x y hx hy => rw [SquareZeroExtCarrier.leftAct_add_right, hx, hy, add_zero]
  | @homogeneous q k =>
    rw [show SquareZeroExtCarrier.leftAct (idemC (F_C.vR i)) k.1 =
        leftActionTotal C C _ _ (idemC (F_C.vR i)) k.1 from rfl,
      bimOf_leftAction (TwistCol.module F_C.K) ⟨_, hC_m _⟩ k.2,
      zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul]
    apply TwistCol.ent_ext; funext j
    change TwistCol.ent F_C.K k.1 j * Env.pt C (idemC (F_C.vR i)) 1 = 0
    rw [← TwistCol.f_ent F_C.K k.1 j, F_C.f_eq]
    generalize TwistCol.ent F_C.K k.1 j = u
    induction u using Env.induction_pt C with
    | h0 => simp
    | hadd x y hx hy => simp only [mul_add, add_mul, hx, hy, add_zero]
    | hpt _ _ r s hr hs =>
      rw [Env.pt_mul_of_zero C (hC_m _) (hC_m _),
        Env.pt_mul C (SetLike.mul_mem_graded hr (hC_m _)) (SetLike.mul_mem_graded (hC_m _) hs)
          (hC_m _) (SetLike.one_mem_graded C.grading),
        ← mul_assoc, hsq i j r, Env.pt_zero_left, smul_zero]

lemma sqz_d_gen {C : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {idemC : Fin n → C.A}
    (hC_m : ∀ v, idemC v ∈ C.grading 0) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C idemC ι)
    (d : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)))
    (hd_fst : ∀ x, (d x).fst =
      C.d x.fst + ∑ i, envAct C (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
    (i : ι) :
    d ⟨0, TwistCol.gen F_C.K i⟩ =
      ⟨F_C.ω i, ∑ j, op (F_C.K.δ j i) • TwistCol.gen F_C.K j⟩ := by
  apply SquareZeroExtCarrier.ext
  · rw [hd_fst, map_zero, zero_add, Finset.sum_eq_single i]
    · rw [TwistCol.ent_gen, Pi.single_eq_same, F_C.f_eq,
        envAct_pt_of_mem C _ _ (hC_m _), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
        F_C.ω_left, F_C.ω_right]
    · intro j _ hji; rw [TwistCol.ent_gen, Pi.single_eq_of_ne hji, map_zero]
    · simp
  · rw [hd_snd]; apply TwistCol.ent_ext; funext l
    change ∑ j, F_C.K.δ l j * TwistCol.ent F_C.K (TwistCol.gen F_C.K i) j +
        TwistCol.sgn F_C.K l • (Env.E C).d (TwistCol.ent F_C.K (TwistCol.gen F_C.K i) l) = _
    rw [TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · rw [TwistCol.ent_gen, Pi.single_eq_same, F_C.K.δ_right, Finset.sum_eq_single l]
      · rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same, F_C.K.δ_left]
        have hd0 : (Env.E C).d ((Pi.single i (F_C.K.f i) : ι → (Env.E C).A) l) = 0 := by
          by_cases h : l = i
          · subst h; rw [Pi.single_eq_same, F_C.K.f_d]
          · rw [Pi.single_eq_of_ne h, map_zero]
        rw [hd0, smul_zero, add_zero]
      · intro j _ hjl; rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_of_ne' hjl, zero_mul]
      · simp
    · intro j _ hji; rw [TwistCol.ent_gen, Pi.single_eq_of_ne hji, mul_zero]
    · simp

lemma sqz_snd_eq_sum {C : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {idemC : Fin n → C.A}
    {ι : Type} [Fintype ι] [DecidableEq ι] (F_C : FreeExtData C idemC ι)
    (d hd_fst hd_snd hd_sq hd_mem hd_leib)
    (k : (bimOf (TwistCol.module F_C.K)).rightModule.M) :
    (⟨0, k⟩ : (twistedSqzDGA F_C d hd_sq hd_mem hd_leib).A) =
      ∑ i, envActAlong C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib).toAlgebraHom
        (F_C.K.deg i) ⟨0, TwistCol.gen F_C.K i⟩ (TwistCol.ent F_C.K k i) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  have h1 : ∀ (i : ι) (u : (Env.E C).A),
      envActAlong C incl.toAlgebraHom (F_C.K.deg i) (⟨0, TwistCol.gen F_C.K i⟩ : B.A) u =
        (⟨0, op u • TwistCol.gen F_C.K i⟩ : B.A) := by
    intro i u
    induction u using Env.induction_pt C with
    | h0 => simp [MulOpposite.op_zero]; rfl
    | hadd x y hx hy =>
      rw [map_add, hx, hy, MulOpposite.op_add, add_smul]
      exact SquareZeroExtCarrier.ext (add_zero _) rfl
    | hpt p q r s hr hs =>
      rw [envActAlong_pt_of_mem C incl.toAlgebraHom (F_C.K.deg i) _ hr s]
      apply SquareZeroExtCarrier.ext (by simp [incl, twistedSqzIncl])
      let J := bimOf (TwistCol.module F_C.K)
      let _ := J.rightModule.rmodule
      have hgen_m := (TwistCol.basis F_C.K).gen_mem i
      have hleft : SquareZeroExtCarrier.leftAct (J := J) r (TwistCol.gen F_C.K i) =
          ((p * F_C.K.deg i).negOnePow : ℤ) •
            (show J.rightModule.M from op (Env.pt C r 1) • TwistCol.gen F_C.K i) := by
        have hgm : (TwistCol.gen F_C.K i : (TwistCol.module F_C.K).M) ∈
            (TwistCol.module F_C.K).grading (F_C.K.deg i) := (TwistCol.basis F_C.K).gen_mem i
        exact (bimOf_leftAction (TwistCol.module F_C.K) ⟨r, hr⟩ hgm).trans rfl
      have hright : ∀ x : J.rightModule.M, op s • x =
          (show J.rightModule.M from
            op (Env.pt C 1 s) • (show (TwistCol.module F_C.K).M from x)) := fun x ↦
        (bimOf_rightMul (TwistCol.module F_C.K) s x).trans rfl
      change ((p * F_C.K.deg i).negOnePow : ℤ) • (SquareZeroExtCarrier.leftAct (J := J) (r * 0) 0 +
          op s • (SquareZeroExtCarrier.leftAct (J := J) r (TwistCol.gen F_C.K i) +
            op (0 : C.A) • (0 : J.rightModule.M))) = _
      rw [mul_zero, SquareZeroExtCarrier.leftAct_zero_left, smul_zero, add_zero, zero_add,
        hleft, hright, smul_comm (op (Env.pt C 1 s))]
      change ((p * F_C.K.deg i).negOnePow : ℤ) • ((p * F_C.K.deg i).negOnePow : ℤ) •
          op (Env.pt C 1 s) • op (Env.pt C r 1) • TwistCol.gen F_C.K i = _
      rw [smul_smul, fte_negOnePow_sq, one_smul, ← mul_smul, ← op_mul,
        Env.pt_mul C hr (SetLike.one_mem_graded C.grading) (SetLike.one_mem_graded C.grading) hs,
        zero_mul, mul_zero, add_zero, Int.negOnePow_zero, one_smul, one_mul, one_mul]
  have h1s : (∑ i, envActAlong C incl.toAlgebraHom (F_C.K.deg i)
      ⟨0, TwistCol.gen F_C.K i⟩ (TwistCol.ent F_C.K k i)) =
      ∑ i, (⟨0, op (TwistCol.ent F_C.K k i) • TwistCol.gen F_C.K i⟩ : B.A) :=
    Finset.sum_congr rfl fun i _ ↦ h1 i _
  change (⟨0, k⟩ : B.A) = _
  rw [h1s]
  have hsum_fst : ∀ (t : Finset ι) (f : ι → (TwistCol.module F_C.K).M),
      (∑ i ∈ t, (⟨0, f i⟩ : B.A)).fst = 0 := by
    intro t f; induction t using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact (zero_add _).trans ih
  have hsum : ∀ (t : Finset ι) (f : ι → (TwistCol.module F_C.K).M),
      (∑ i ∈ t, (⟨0, f i⟩ : B.A)).snd = ∑ i ∈ t, f i := by
    intro t f; induction t using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg (f a + ·) ih
  apply SquareZeroExtCarrier.ext (hsum_fst _ _).symm
  · apply TwistCol.ent_ext; funext j
    rw [hsum, TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single j]
    · rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same, TwistCol.f_ent]
    · intro i _ hij; rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_of_ne' hij, zero_mul]
    · simp

/-- Finite direct product of right DG `A`-modules. -/
def piDGMod {A : DifferentialGradedAlgebra.{0, 0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : κ → DifferentialGradedModule.{0, 0, 0} A) : DifferentialGradedModule.{0, 0, 0} A :=
  let gr : ℤ → Submodule R (∀ i, (E i).M) := fun n ↦
    { carrier := {x | ∀ i, x i ∈ (E i).grading n}
      add_mem' := fun hx hy i ↦ add_mem (hx i) (hy i)
      zero_mem' := fun _ ↦ Submodule.zero_mem _
      smul_mem' := fun r _ hx i ↦ Submodule.smul_mem _ r (hx i) }
  have hint : DirectSum.IsInternal gr := by
    classical
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
    · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s z hz hsum n hn; funext i
      have h1 : ∑ m ∈ s, z m i = 0 := by simpa [Finset.sum_apply] using congrFun hsum i
      exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        (DirectSum.Decomposition.isInternal (E i).grading).submodule_iSupIndep
        s (fun m ↦ z m i) (fun m hm ↦ hz m hm i) h1 n hn
    · have hx : x = ∑ i, ∑ m ∈ (DirectSum.decompose (E i).grading (x i)).support,
          Pi.single (M := fun j ↦ (E j).M) i
            ((DirectSum.decompose (E i).grading (x i) m : (E i).grading m) : (E i).M) := by
        funext j; simp only [Finset.sum_apply]
        rw [Finset.sum_eq_single j]
        · simp only [Pi.single_eq_same]; exact (DirectSum.sum_support_decompose _ (x j)).symm
        · intro i _ hij; exact Finset.sum_eq_zero fun _ _ ↦ Pi.single_eq_of_ne' hij _
        · simp
      rw [hx]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun m _ ↦
        Submodule.mem_iSup_of_mem m fun j ↦ ?_
      by_cases h : j = i
      · subst h; simp [SetLike.coe_mem]
      · simp [Pi.single_eq_of_ne h]
  letI := hint.chooseDecomposition
  { M := ∀ i, (E i).M
    grading := gr
    smul_mem := fun n m x a hx ha i ↦ (E i).smul_mem n m (x i) a (hx i) ha
    d := { toFun := fun x i ↦ (E i).d (x i)
           map_add' := fun _ _ ↦ funext fun i ↦ map_add (E i).d _ _
           map_smul' := fun r _ ↦ funext fun i ↦ map_smul (E i).d r _ }
    d_comp_d := LinearMap.ext fun x ↦ funext fun i ↦ LinearMap.congr_fun (E i).d_comp_d (x i)
    d_mem := fun n x hx i ↦ (E i).d_mem n (x i) (hx i)
    leibniz := fun n m x a hx ha ↦ funext fun i ↦ (E i).leibniz n m (x i) a (hx i) ha }

lemma kProj_piDGMod {A : DifferentialGradedAlgebra.{0, 0} R} {κ : Type} [Fintype κ] [DecidableEq κ]
    (E : κ → DifferentialGradedModule.{0, 0, 0} A) (hE : ∀ i, kProj A (E i)) :
    kProj A (piDGMod E) :=
  kProj_pi E hE
    (fun i ↦ { toFun := LinearMap.single R (fun j ↦ (E j).M) i
               map_smul := fun x a ↦ funext fun j ↦ by
                 change Pi.single (M := fun k ↦ (E k).M) i (op a • x) j =
                   op a • Pi.single (M := fun k ↦ (E k).M) i x j
                 by_cases h : j = i
                 · subst h; simp
                 · simp [Pi.single_eq_of_ne h]
               map_grading := fun n x hx j ↦ by
                 change Pi.single (M := fun k ↦ (E k).M) i x j ∈ (E j).grading n
                 by_cases h : j = i
                 · subst h; simpa
                 · simp [Pi.single_eq_of_ne h]
               map_d := LinearMap.ext fun x ↦ funext fun j ↦ by
                 change Pi.single (M := fun k ↦ (E k).M) i ((E i).d x) j =
                   (E j).d (Pi.single (M := fun k ↦ (E k).M) i x j)
                 by_cases h : j = i
                 · subst h; simp
                 · simp [Pi.single_eq_of_ne h] })
    (fun i ↦ { toFun := LinearMap.proj i, map_smul := fun _ _ ↦ rfl
               map_grading := fun _ _ hx ↦ hx i, map_d := rfl })
    (fun x ↦ funext fun j ↦ by
      change (∑ i : κ, Pi.single (M := fun k ↦ (E k).M) i (x i)) j = x j
      simp [Finset.sum_apply])

/-- Helper: right-`A` action on `extG L P` for `L : DGMod (groundDGA R)` and `P : DGMod A`. -/
lemma extG_op_smul_tmul {A : DifferentialGradedAlgebra.{0, 0} R}
    (L : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) (P : DifferentialGradedModule.{0, 0, 0} A)
    (a : A.A) (l : L.M) (p : P.M) :
    let x : (extG L P).M := l ⊗ₜ[R] p
    op a • x = l ⊗ₜ[R] (op a • p) := by
  intro x
  change dgExtAct L P (GradedTensorProduct.of R (groundDGA R).grading A.grading (1 ⊗ₜ[R] a))
    (l ⊗ₜ[R] p) = _
  induction p using DirectSum.Decomposition.inductionOn P.grading with
  | zero => simp [TensorProduct.tmul_zero, map_zero, smul_zero]
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, hx, hy, smul_add, TensorProduct.tmul_add]
  | @homogeneous q p =>
    simpa using dgExtAct_tmul L P ⟨1, ground_mem 1⟩ a l p

lemma extG_d_tmul {A : DifferentialGradedAlgebra.{0, 0} R}
    (L : DifferentialGradedModule.{0, 0, 0} (groundDGA R)) (P : DifferentialGradedModule.{0, 0, 0} A)
    {n : ℤ} {l : L.M} (hl : l ∈ L.grading n) (p : P.M) :
    (extG L P).d (l ⊗ₜ[R] p) = L.d l ⊗ₜ[R] p + (n.negOnePow : ℤ) • (l ⊗ₜ[R] P.d p) :=
  dgExtDifferential_tmul L P n ⟨l, hl⟩ p

/-- A strict DG module map with a two-sided `R`-linear inverse is a DG module isomorphism. -/
def dgModIsoOfEquiv {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (f : M ⟶ N) (g : N.M →ₗ[R] M.M)
    (hfg : ∀ y, f.toFun (g y) = y) (hgf : ∀ x, g (f.toFun x) = x) : M ≅ N where
  hom := f
  inv :=
    { toFun := g
      map_smul := fun y a ↦ by
        rw [← hgf (op a • g y), f.map_smul, hfg]
      map_grading := fun n y hy ↦ by
        classical
        have hdec : g y = ∑ m ∈ (DirectSum.decompose M.grading (g y)).support,
            ((DirectSum.decompose M.grading (g y) m : M.grading m) : M.M) :=
          (DirectSum.sum_support_decompose M.grading (g y)).symm
        have hfy := congrArg f.toFun hdec
        rw [hfg, map_sum] at hfy
        let s := (DirectSum.decompose M.grading (g y)).support ∪ {n}
        let z : ℤ → N.M := fun m ↦
          f.toFun ((DirectSum.decompose M.grading (g y) m : M.grading m) : M.M) -
            if m = n then y else 0
        have hz_mem : ∀ m ∈ s, z m ∈ N.grading m := fun m _ ↦ by
          dsimp only [z]; split_ifs with hm
          · subst hm; exact sub_mem (f.map_grading m _ (SetLike.coe_mem _)) hy
          · rw [sub_zero]; exact f.map_grading m _ (SetLike.coe_mem _)
        have hz_sum : ∑ m ∈ s, z m = 0 := by
          simp only [z, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          rw [if_pos (Finset.mem_union_right _ (Finset.mem_singleton_self n)),
            ← Finset.sum_subset Finset.subset_union_left (fun m _ hm ↦ by
              simp [DFinsupp.notMem_support_iff.mp hm]), ← hfy, sub_self]
        have hzero := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
          (DirectSum.Decomposition.isInternal N.grading).submodule_iSupIndep s z hz_mem hz_sum
        rw [hdec, Finset.sum_eq_single n]
        · exact SetLike.coe_mem _
        · intro m hm hmn
          have h1 := hzero m (Finset.mem_union_left _ hm)
          simp only [z, hmn, ite_false, sub_zero] at h1
          have h2 := congrArg g h1; rwa [hgf, map_zero] at h2
        · intro hn
          have h0 : DirectSum.decompose M.grading (g y) n = 0 := DFinsupp.notMem_support_iff.mp hn
          rw [h0, ZeroMemClass.coe_zero]
      map_d := LinearMap.ext fun y ↦ by
        change g (N.d y) = M.d (g y)
        have hfd : ∀ x, f.toFun (M.d x) = N.d (f.toFun x) := fun x ↦ LinearMap.congr_fun f.map_d x
        rw [← hgf (M.d (g y)), hfd, hfg] }
  hom_inv_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hgf)
  inv_hom_id := DifferentialGradedModule.Hom.ext (LinearMap.ext hfg)

/-- Helper: `(Env.E A) * pt eL eR` shifted by `-d₀` is `kProj A` when `A` is `kProj` over `R`. -/
lemma kProj_envCorner {A : DifferentialGradedAlgebra.{0, 0} R}
    (hA : kProj (groundDGA R) (restrictScalars (baseHom A) (regularModule A)))
    (eL eR : A.A) (hLm : eL ∈ A.grading 0) (hLd : A.d eL = 0) (hLi : eL * eL = eL)
    (hRm : eR ∈ A.grading 0) (hRd : A.d eR = 0) (hRi : eR * eR = eR) (d₀ : ℤ) :
    kProj A (restrictScalars (tensorIncludeRightHom (oppAlgebra A) A)
      ((idemRightProj (Env.E A) (Env.pt A eL eR) (by simpa using Env.pt_mem A hLm hRm)
        (by rw [Env.pt_d A hLm eR, hLd, hRd, Env.pt_zero_left, Env.pt_zero_right, smul_zero,
          add_zero])).shift (-d₀))) := by
  let f := Env.pt A eL eR
  have hfm : f ∈ (Env.E A).grading 0 := by simpa using Env.pt_mem A hLm hRm
  have hfd : (Env.E A).d f = 0 := by
    rw [Env.pt_d A hLm eR, hLd, hRd, Env.pt_zero_left, Env.pt_zero_right, smul_zero, add_zero]
  let L := idemCorner (regularModule A) eL hLm hLd
  let P := (idemRightProj A eR hRm hRd).shift (-d₀)
  let M₁ := restrictScalars (tensorIncludeRightHom (oppAlgebra A) A)
    ((idemRightProj (Env.E A) f hfm hfd).shift (-d₀))
  let mkL : A.A → L.M := fun r ↦ ⟨Env.tw A d₀ (r * eL), by
    change _ * eL = _; rw [← Env.tw_mul_of_zero A d₀ _ hLm, mul_assoc, hLi]⟩
  let mkP : A.A → P.M := fun s ↦ ⟨eR * s, by change eR * _ = _; rw [← mul_assoc, hRi]⟩
  let toL : (Env.E A).A →ₗ[R] (extG L P).M := Env.liftE A
    { toFun := fun r ↦
        { toFun := fun s ↦ mkL r ⊗ₜ[R] mkP s
          map_add' := fun _ _ ↦ by rw [← TensorProduct.tmul_add]; congr 1; exact Subtype.ext (mul_add _ _ _)
          map_smul' := fun c _ ↦ by
            rw [RingHom.id_apply, ← TensorProduct.tmul_smul]; congr 1; exact Subtype.ext (mul_smul_comm c _ _) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        change mkL _ ⊗ₜ[R] mkP _ = mkL _ ⊗ₜ[R] mkP _ + mkL _ ⊗ₜ[R] mkP _
        rw [← TensorProduct.add_tmul]; congr 1
        exact Subtype.ext (show Env.tw A d₀ ((_ + _) * eL) = Env.tw A d₀ (_ * eL) + Env.tw A d₀ (_ * eL) by
          rw [add_mul, map_add])
      map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ by
        change mkL _ ⊗ₜ[R] mkP _ = c • (mkL _ ⊗ₜ[R] mkP _)
        rw [TensorProduct.smul_tmul']; congr 1
        exact Subtype.ext (show Env.tw A d₀ ((c • _) * eL) = c • Env.tw A d₀ (_ * eL) by
          rw [smul_mul_assoc, map_smul]) }
  have hto_pt : ∀ r s, toL (Env.pt A r s) = mkL r ⊗ₜ[R] mkP s := Env.liftE_pt A _
  let invL : (extG L P).M →ₗ[R] M₁.M := TensorProduct.lift
    { toFun := fun r ↦
        { toFun := fun s ↦ ⟨Env.pt A (Env.tw A d₀ r.1) s.1, by
            change f * Env.pt A _ _ = _
            have hr2 : r.1 * eL = r.1 := r.2
            have hs2 : eR * s.1 = s.1 := s.2
            rw [Env.pt_mul_of_zero A hLm hRm, ← Env.tw_mul_of_zero A d₀ _ hLm, hr2, hs2]⟩
          map_add' := fun _ _ ↦ Subtype.ext (Env.pt_add_right A _ _ _)
          map_smul' := fun c _ ↦ Subtype.ext (Env.pt_smul_right A c _ _) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by
        change Env.pt A (Env.tw A d₀ (_ + _)) _ = Env.pt A _ _ + Env.pt A _ _
        simp [map_add, Env.pt_add_left])
      map_smul' := fun c _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (by
        change Env.pt A (Env.tw A d₀ (c • _)) _ = c • Env.pt A _ _
        simp [map_smul, Env.pt_smul_left]) }
  have hto_smul : ∀ u a, toL (u * Env.pt A 1 a) = op a • toL u := by
    intro u a; induction u using Env.induction_pt A with
    | h0 => simp [zero_mul, map_zero, smul_zero]
    | hadd _ _ hx hy => rw [add_mul, map_add, map_add, smul_add, hx, hy]
    | hpt p q r s hr hs =>
      induction a using DirectSum.Decomposition.inductionOn A.grading with
      | zero => simp [Env.pt_zero_right, mul_zero, map_zero, MulOpposite.op_zero]
      | add _ _ hx hy => simp only [Env.pt_add_right, mul_add, map_add, MulOpposite.op_add, add_smul, hx, hy]
      | @homogeneous m a =>
        rw [Env.pt_mul A hr hs (SetLike.one_mem_graded A.grading) a.2]
        simp only [mul_zero, add_zero, Int.negOnePow_zero, one_smul, one_mul, hto_pt, extG_op_smul_tmul]
        congr 1; exact Subtype.ext (mul_assoc eR s a.1).symm
  have hto_d : ∀ u, toL (((-d₀).negOnePow : ℤ) • (Env.E A).d u) = (extG L P).d (toL u) := by
    intro u; induction u using Env.induction_pt A with
    | h0 => simp [map_zero, smul_zero]
    | hadd _ _ hx hy => simp only [map_add, smul_add, hx, hy]
    | hpt p q r s hr hs =>
      have hdr : A.d (r * eL) = A.d r * eL := by
        have := A.leibniz p 0 r eL hr hLm; rwa [hLd, mul_zero, smul_zero, add_zero] at this
      have hds : A.d (eR * s) = eR * A.d s := by
        have := A.leibniz 0 q eR s hRm hs
        rwa [hRd, zero_mul, zero_add, Int.negOnePow_zero, Units.val_one, one_zsmul] at this
      have htw0 : Env.tw A d₀ (r * eL) = ((p * d₀).negOnePow : ℤ) • (r * eL) :=
        Env.tw_of_mem A d₀ (by simpa using SetLike.mul_mem_graded hr hLm)
      have htw1 : Env.tw A d₀ (A.d r * eL) = (((p + 1) * d₀).negOnePow : ℤ) • (A.d r * eL) :=
        Env.tw_of_mem A d₀ (by simpa using SetLike.mul_mem_graded (A.d_mem p r hr) hLm)
      have hrm : mkL r ∈ L.grading p := by
        change Env.tw A d₀ (r * eL) ∈ A.grading p; rw [htw0]
        exact Submodule.smul_of_tower_mem _ _ (by simpa using SetLike.mul_mem_graded hr hLm)
      rw [Env.pt_d A hr s, map_zsmul, map_add, map_zsmul, hto_pt, hto_pt, hto_pt, extG_d_tmul L P hrm]
      have hmk1 : mkL (A.d r) = (((p + 1) * d₀).negOnePow : ℤ) • (⟨A.d r * eL, by
          change _ * eL = _; rw [mul_assoc, hLi]⟩ : L.M) := Subtype.ext htw1
      have hmk0 : mkL r = ((p * d₀).negOnePow : ℤ) • (⟨r * eL, by
          change _ * eL = _; rw [mul_assoc, hLi]⟩ : L.M) := Subtype.ext htw0
      have hdmk : L.d (mkL r) = ((p * d₀).negOnePow : ℤ) • (⟨A.d r * eL, by
          change _ * eL = _; rw [mul_assoc, hLi]⟩ : L.M) := Subtype.ext (by
        change A.d (Env.tw A d₀ (r * eL)) = ((p * d₀).negOnePow : ℤ) • (A.d r * eL)
        rw [htw0, map_zsmul, hdr])
      have hdmkP : P.d (mkP s) = ((-d₀).negOnePow : ℤ) • mkP (A.d s) := Subtype.ext (by
        change ((-d₀).negOnePow : ℤ) • A.d (eR * s) = ((-d₀).negOnePow : ℤ) • (eR * A.d s)
        rw [hds])
      rw [hdmk, hdmkP, hmk1, hmk0]
      simp only [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul]
      congr 1 <;> congr 1
      · rw [fte_negOnePow_neg, ← fte_negOnePow_add]; exact env_negOnePow_val_eq ⟨d₀, by ring⟩
      · rw [fte_negOnePow_neg, ← fte_negOnePow_add, ← fte_negOnePow_add, ← fte_negOnePow_add,
          ← fte_negOnePow_add]; exact env_negOnePow_val_eq ⟨0, by ring⟩
  let toH : M₁ ⟶ extG L P :=
    { toFun := toL.comp (idemRightProjSub (Env.E A) f).subtype
      map_smul := fun u a ↦ by
        change toL (u.1 * (tensorIncludeRightHom (oppAlgebra A) A).toAlgebraHom a) = _
        rw [Env.includeRight_eq]; exact hto_smul u.1 a
      map_grading := fun n u hu ↦ by
        change u.1 ∈ tensorProductGrading (oppAlgebra A) A (n + -d₀) at hu
        refine Submodule.span_induction (p := fun z _ ↦ toL z ∈ (extG L P).grading n) ?_
          (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
          (fun c _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) hu
        rintro _ ⟨p, q, r', s, hr', hs, hpq, rfl⟩
        obtain ⟨r, rfl⟩ := (Env.lo A).surjective r'
        have hr : r ∈ A.grading p := by
          have := ((opposite R A).mem_grading_iff p (Env.lo A r)).mp hr'; rwa [Env.equiv_lo] at this
        change toL (Env.pt A r s) ∈ _; rw [hto_pt]
        exact Submodule.subset_span ⟨p, q + d₀, _, _, by
            change Env.tw A d₀ (r * eL) ∈ A.grading p
            rw [Env.tw_of_mem A d₀ (by simpa using SetLike.mul_mem_graded hr hLm)]
            exact Submodule.smul_of_tower_mem _ _ (by simpa using SetLike.mul_mem_graded hr hLm),
          by change eR * s ∈ A.grading (q + d₀ + -d₀); rw [add_neg_cancel_right]
             simpa using SetLike.mul_mem_graded hRm hs,
          by omega, rfl⟩
      map_d := LinearMap.ext fun u ↦ hto_d u.1 }
  have e : M₁ ≅ extG L P := dgModIsoOfEquiv toH invL
    (fun x ↦ by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add _ _ h1 h2 => simp only [map_add, h1, h2]
      | tmul r s =>
        change toL (Env.pt A (Env.tw A d₀ r.1) s.1) = r ⊗ₜ[R] s
        rw [hto_pt]; congr 1
        · exact Subtype.ext (by
            change Env.tw A d₀ (Env.tw A d₀ r.1 * eL) = r.1
            rw [← Env.tw_mul_of_zero A d₀ _ hLm, Env.tw_tw]; exact r.2)
        · exact Subtype.ext s.2)
    (fun u ↦ by
      have hu : ∀ z : (Env.E A).A, (invL (toL z)).1 = f * z := fun z ↦ by
        induction z using Env.induction_pt A with
        | h0 => simp
        | hadd _ _ h1 h2 =>
          rw [map_add, map_add, mul_add]
          exact congrArg₂ (· + ·) h1 h2
        | hpt _ _ r s _ _ =>
          rw [hto_pt]; change Env.pt A (Env.tw A d₀ (Env.tw A d₀ (r * eL))) (eR * s) = _
          rw [Env.tw_tw, Env.pt_mul_of_zero A hLm hRm]
      exact Subtype.ext ((hu u.1).trans u.2))
  exact kProj_of_iso e.symm (kProj_extG (kProj_idemCorner _ eL hLm hLd hLi hA)
    (kProj_shift (kProj_idemRightProj A eR hRm hRd hRi) (-d₀)))

/-- DG submodule on the fixed-point set of a degree-0 `R`-linear endomorphism `p`. -/
def dgModFixedSub {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (p : M.M →ₗ[R] M.M)
    (hp_mem : ∀ n x, x ∈ M.grading n → p x ∈ M.grading n)
    (hp_smul : ∀ (x : M.M) (a : A.A), p x = x → p (op a • x) = op a • x)
    (hp_d : ∀ x, p x = x → p (M.d x) = M.d x) : DifferentialGradedModule.{0, 0, 0} A :=
  let sub : Submodule R M.M := LinearMap.eqLocus p LinearMap.id
  letI : DirectSum.Decomposition (fun n ↦ (M.grading n).comap sub.subtype) :=
    (isInternal_fixed_comap M.grading sub p (fun _ ↦ Iff.rfl) hp_mem).chooseDecomposition
  letI : Module A.Aᵐᵒᵖ sub :=
    { smul := fun a x ↦ ⟨op a.unop • x.1, hp_smul x.1 a.unop x.2⟩
      one_smul := fun _ ↦ Subtype.ext (one_smul _ _)
      mul_smul := fun a b x ↦ Subtype.ext (by
        change op (a * b).unop • x.1 = op a.unop • op b.unop • x.1; rw [unop_mul, op_mul, mul_smul])
      smul_zero := fun _ ↦ Subtype.ext (smul_zero _)
      smul_add := fun _ _ _ ↦ Subtype.ext (smul_add _ _ _)
      add_smul := fun a b x ↦ Subtype.ext (by
        change op (a + b).unop • x.1 = op a.unop • x.1 + op b.unop • x.1
        rw [MulOpposite.unop_add, MulOpposite.op_add, add_smul])
      zero_smul := fun x ↦ Subtype.ext (by
        change op (0 : A.Aᵐᵒᵖ).unop • x.1 = 0; rw [MulOpposite.unop_zero, MulOpposite.op_zero, zero_smul]) }
  { M := sub
    grading := fun n ↦ (M.grading n).comap sub.subtype
    smul_mem := fun n m x a hx ha ↦ M.smul_mem n m x.1 a hx ha
    isScalarTower := ⟨fun r a x ↦ Subtype.ext (by
      change op (r • a).unop • x.1 = r • op a.unop • x.1
      rw [unop_smul, op_smul, smul_assoc])⟩
    d := { toFun := fun x ↦ ⟨M.d x.1, hp_d x.1 x.2⟩
           map_add' := fun _ _ ↦ Subtype.ext (map_add M.d _ _)
           map_smul' := fun r _ ↦ Subtype.ext (map_smul M.d r _) }
    d_comp_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun M.d_comp_d x.1)
    d_mem := fun n x hx ↦ M.d_mem n x.1 hx
    leibniz := fun n m x a hx ha ↦ Subtype.ext (M.leibniz n m x.1 a hx ha) }

/-- The twisted square-zero extension `B_dga` is homotopically projective over `C`. -/
theorem kProj_twistedSqz_over_C (C : FiniteDirectedDGA R) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C.toDGA C.idem ι) (wt : ι → ℕ)
    (hwt : ∀ j i, F_C.K.δ j i ≠ 0 → wt j < wt i)
    (d : SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)))
    (hd_fst : ∀ x, (d x).fst =
      C.toDGA.d x.fst + ∑ i, envAct C.toDGA (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
    (hd_sq hd_mem hd_leib) :
    kProj C.toDGA (restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)
      (regularModule (twistedSqzDGA F_C d hd_sq hd_mem hd_leib))) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let BC := restrictScalars incl (regularModule B)
  let tr : ℕ → BC.M →ₗ[R] BC.M := fun K ↦
    { toFun := fun (x : B.A) ↦
        ⟨x.fst, (⟨fun i ↦ if wt i < K then TwistCol.ent F_C.K x.snd i else 0, fun i ↦ by
          dsimp only; split_ifs with h
          · exact TwistCol.f_ent F_C.K x.snd i
          · exact mul_zero _⟩ : TwistCol.sub F_C.K)⟩
      map_add' := fun x y ↦ SquareZeroExtCarrier.ext rfl (TwistCol.ent_ext F_C.K (funext fun i ↦ by
        change (if wt i < K then TwistCol.ent F_C.K (x.snd + y.snd) i else 0) =
          (if wt i < K then TwistCol.ent F_C.K x.snd i else 0) +
            (if wt i < K then TwistCol.ent F_C.K y.snd i else 0)
        split_ifs
        · rfl
        · exact (add_zero _).symm))
      map_smul' := fun r x ↦ SquareZeroExtCarrier.ext rfl (TwistCol.ent_ext F_C.K (funext fun i ↦ by
        change (if wt i < K then r • TwistCol.ent F_C.K x.snd i else 0) =
          r • (if wt i < K then TwistCol.ent F_C.K x.snd i else 0)
        split_ifs <;> simp)) }
  have htr_eq : ∀ K (x : BC.M), tr K x = x ↔ ∀ i, K ≤ wt i → TwistCol.ent F_C.K x.snd i = 0 := by
    intro K (x : B.A); constructor
    · intro h i hi
      have h1 := congrFun (congrArg (fun z : B.A ↦ TwistCol.ent F_C.K z.snd) h) i
      change (if wt i < K then TwistCol.ent F_C.K x.snd i else 0) = _ at h1
      rw [ite_eq_right (Nat.not_lt.mpr hi)] at h1; exact h1.symm
    · intro h
      refine SquareZeroExtCarrier.ext rfl (TwistCol.ent_ext F_C.K (funext fun i ↦ ?_))
      change (if wt i < K then TwistCol.ent F_C.K x.snd i else 0) = _
      split_ifs with hi
      · rfl
      · exact (h i (Nat.not_lt.mp hi)).symm
  have htr_smul : ∀ K (x : BC.M) (c : C.toDGA.A), tr K (op c • x) = op c • tr K x := by
    intro K (x : B.A) c
    refine SquareZeroExtCarrier.ext rfl (TwistCol.ent_ext F_C.K (funext fun i ↦ ?_))
    have hr : ∀ y : (bimOf (TwistCol.module F_C.K)).rightModule.M,
        TwistCol.ent F_C.K (rightMulLin _ c y) i = TwistCol.ent F_C.K y i * Env.pt C.toDGA 1 c :=
      fun y ↦ by rw [bimOf_rightMul]; rfl
    change (if wt i < K then TwistCol.ent F_C.K (SquareZeroExtCarrier.leftAct x.fst 0 +
        rightMulLin _ c x.snd) i else 0) =
      TwistCol.ent F_C.K (SquareZeroExtCarrier.leftAct x.fst 0 + rightMulLin _ c (tr K x).snd) i
    rw [SquareZeroExtCarrier.leftAct_zero_right, zero_add, zero_add, hr, hr]
    change (if wt i < K then _ else 0) = (if wt i < K then _ else 0) * _
    split_ifs <;> simp
  have htr_mem : ∀ K n (x : BC.M), x ∈ BC.grading n → tr K x ∈ BC.grading n := by
    intro K n x hx; refine ⟨hx.1, fun i ↦ ?_⟩
    change (if wt i < K then TwistCol.ent F_C.K x.snd i else 0) ∈ _
    split_ifs
    · exact hx.2 i
    · exact Submodule.zero_mem _
  let F : ℕ → DifferentialGradedModule.{0, 0, 0} C.toDGA := fun K ↦
    dgModFixedSub BC (tr K) (htr_mem K) (fun x c hx ↦ by rw [htr_smul, hx]) (fun x hx ↦ by
      rw [htr_eq] at hx ⊢; intro j hj; change TwistCol.ent F_C.K (d x).snd j = 0; rw [hd_snd]
      change ∑ i, F_C.K.δ j i * TwistCol.ent F_C.K x.snd i +
          TwistCol.sgn F_C.K j • (Env.E C.toDGA).d (TwistCol.ent F_C.K x.snd j) = 0
      rw [hx j hj, map_zero, smul_zero, add_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hδ : F_C.K.δ j i = 0
      · rw [hδ, zero_mul]
      · rw [hx i (Nat.le_of_lt (Nat.lt_of_le_of_lt hj (hwt j i hδ))), mul_zero])
  have hF : ∀ K, kProj C.toDGA (F K) := by
    intro K; induction K with
    | zero =>
      refine kProj_of_iso (M := regularModule C.toDGA) (dgModIsoOfEquiv
        { toFun := { toFun := fun c ↦ ⟨⟨c, 0⟩, (htr_eq 0 ⟨c, 0⟩).mpr fun _ _ ↦ rfl⟩
                     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun c a ↦ Subtype.ext (incl.toAlgebraHom.map_mul c a)
          map_grading := fun _ _ hc ↦ ⟨hc, Submodule.zero_mem _⟩
          map_d := LinearMap.ext fun c ↦ Subtype.ext (incl.map_d c) }
        { toFun := fun x ↦ x.1.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        (fun x ↦ Subtype.ext (SquareZeroExtCarrier.ext rfl (TwistCol.ent_ext F_C.K (funext fun i ↦
          ((htr_eq 0 x.1).mp x.2 i (Nat.zero_le _)).symm)))) (fun _ ↦ rfl))
        (by
          refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN g ↦ ?_
          have h1 : g.toFun 1 ∈ N.grading (-1 + 1) := by
            simpa using g.map_grading 0 1 (SetLike.one_mem_graded _)
          obtain ⟨y, hym, hyd⟩ := exists_d_eq_of_acyclic hN (-1) _ h1 (by
            have h1d : g.toFun (C.toDGA.d 1) = N.d (g.toFun 1) := LinearMap.congr_fun g.map_d 1
            rw [d_one, map_zero] at h1d; exact h1d.symm)
          refine (General.isNullHomotopic_iff_homotopic_zero g).mp ⟨
            { toFun := fun c ↦ op c • y, map_add' := fun _ _ ↦ by rw [MulOpposite.op_add, add_smul]
              map_smul' := fun a c ↦ by
                change op (c * a.unop) • y = a • op c • y; rw [op_mul, op_unop, mul_smul] },
            fun n c hc ↦ N.mem_grading_congr (by omega) (N.smul_mem (-1) n y c hym hc), fun c ↦ ?_⟩
          induction c using DirectSum.Decomposition.inductionOn C.toDGA.grading with
          | zero => simp [MulOpposite.op_zero]
          | add _ _ h1 h2 => simp only [map_add, MulOpposite.op_add, add_smul, h1, h2]; abel
          | @homogeneous n c =>
            change g.toFun c.1 = N.d (op c.1 • y) + op (C.toDGA.d c.1) • y
            rw [N.leibniz (-1) n y c.1 hym c.2, hyd, Int.negOnePow_neg, Int.negOnePow_one,
              Units.val_neg, Units.val_one, neg_one_zsmul, neg_add_cancel_right, ← g.map_smul]
            congr 1; exact (one_mul c.1).symm)
    | succ K ih =>
      let κ := {i : ι // wt i = K}
      let Q : κ → DifferentialGradedModule.{0, 0, 0} C.toDGA := fun c ↦
        restrictScalars (tensorIncludeRightHom (oppAlgebra C.toDGA) C.toDGA)
          ((idemRightProj (Env.E C.toDGA) (F_C.K.f c.1) (F_C.K.f_mem c.1) (F_C.K.f_d c.1)).shift
            (-F_C.K.deg c.1))
      have hQ : ∀ c : κ, kProj C.toDGA (Q c) := fun c ↦ by
        have := kProj_envCorner (kProj_ground_of_fd C) (C.idem (F_C.vL c.1)) (C.idem (F_C.vR c.1))
          (C.idem_deg0 _) (C.idem_d _) (C.idem_self _) (C.idem_deg0 _) (C.idem_d _)
          (C.idem_self _) (F_C.K.deg c.1)
        exact kProj_of_iso (dgModIsoOfEquiv (M := restrictScalars
            (tensorIncludeRightHom (oppAlgebra C.toDGA) C.toDGA)
            ((idemRightProj (Env.E C.toDGA) (Env.pt C.toDGA (C.idem (F_C.vL c.1))
              (C.idem (F_C.vR c.1))) _ _).shift (-F_C.K.deg c.1))) (N := Q c)
          { toFun := { toFun := fun u ↦ ⟨u.1, by rw [F_C.f_eq]; exact u.2⟩
                       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
            map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
          { toFun := fun u ↦ ⟨u.1, by rw [← F_C.f_eq]; exact u.2⟩
            map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          (fun _ ↦ rfl) (fun _ ↦ rfl)) this
      have htr_id : ∀ x, tr K (tr K x) = tr K x := fun x ↦ (htr_eq K _).mpr fun i hi ↦ by
        change (if wt i < K then _ else 0) = 0; rw [ite_eq_right (Nat.not_lt.mpr hi)]
      let f : F K ⟶ F (K + 1) :=
        { toFun := { toFun := fun x ↦ ⟨x.1, (htr_eq _ _).mpr fun i hi ↦
                       (htr_eq K _).mp x.2 i (Nat.le_of_succ_le hi)⟩
                     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
      let g : F (K + 1) ⟶ piDGMod Q :=
        { toFun := { toFun := fun x c ↦ ⟨TwistCol.ent F_C.K x.1.snd c.1, TwistCol.f_ent _ _ _⟩
                     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun x a ↦ funext fun c ↦ Subtype.ext (by
            have hr := bimOf_rightMul (TwistCol.module F_C.K) a x.1.snd
            change TwistCol.ent F_C.K (SquareZeroExtCarrier.leftAct x.1.fst 0 +
                rightMulLin _ a x.1.snd) c.1 = _
            rw [SquareZeroExtCarrier.leftAct_zero_right, zero_add]
            exact (congrFun (congrArg (TwistCol.ent F_C.K) hr) c.1).trans (by
              rw [TwistCol.ent_smul]; change TwistCol.ent F_C.K x.1.snd c.1 * Env.pt C.toDGA 1 a =
                TwistCol.ent F_C.K x.1.snd c.1 * (tensorIncludeRightHom _ _).toAlgebraHom a
              rw [Env.includeRight_eq]))
          map_grading := fun n x hx c ↦ by
            change TwistCol.ent F_C.K x.1.snd c.1 ∈ (Env.E C.toDGA).grading (n + -F_C.K.deg c.1)
            rw [← sub_eq_add_neg]; exact hx.2 c.1
          map_d := LinearMap.ext fun x ↦ funext fun c ↦ Subtype.ext (by
            change TwistCol.ent F_C.K (d x.1).snd c.1 =
              ((-F_C.K.deg c.1).negOnePow : ℤ) • (Env.E C.toDGA).d (TwistCol.ent F_C.K x.1.snd c.1)
            rw [hd_snd]
            change ∑ i, F_C.K.δ c.1 i * TwistCol.ent F_C.K x.1.snd i +
              ((F_C.K.deg c.1).negOnePow : ℤ) • _ = _
            rw [fte_negOnePow_neg, Finset.sum_eq_zero (fun i _ ↦ by
              by_cases hδ : F_C.K.δ c.1 i = 0
              · rw [hδ, zero_mul]
              · rw [(htr_eq _ _).mp x.2 i (by have := hwt c.1 i hδ; have := c.2; omega), mul_zero]),
              zero_add]; rfl) }
      let sK : (F (K + 1)).M →ₗ[C.toDGA.Aᵐᵒᵖ] (F K).M :=
        { toFun := fun x ↦ ⟨tr K x.1, htr_id x.1⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add (tr K) _ _)
          map_smul' := fun a x ↦ Subtype.ext (htr_smul K x.1 a.unop) }
      let sQ : (piDGMod Q).M →ₗ[C.toDGA.Aᵐᵒᵖ] (F (K + 1)).M :=
        { toFun := fun q ↦ ⟨⟨0, (⟨fun i ↦ if hi : wt i = K then (q ⟨i, hi⟩).1 else 0, fun i ↦ by
            dsimp only; split_ifs with hi
            · exact (q ⟨i, hi⟩).2
            · exact mul_zero _⟩ : TwistCol.sub F_C.K)⟩, (htr_eq _ _).mpr fun i hi ↦ by
              change (if h : wt i = K then _ else 0) = 0; rw [dite_eq_right (by omega)]⟩
          map_add' := fun q₁ q₂ ↦ Subtype.ext (SquareZeroExtCarrier.ext (add_zero _).symm
            (TwistCol.ent_ext F_C.K (funext fun i ↦ by
              change (if hi : wt i = K then (q₁ ⟨i, hi⟩).1 + (q₂ ⟨i, hi⟩).1 else 0) =
                (if hi : wt i = K then (q₁ ⟨i, hi⟩).1 else 0) +
                  (if hi : wt i = K then (q₂ ⟨i, hi⟩).1 else 0)
              split_ifs <;> [rfl; exact (add_zero _).symm])))
          map_smul' := fun a q ↦ Subtype.ext (SquareZeroExtCarrier.ext (zero_mul _).symm
            (TwistCol.ent_ext F_C.K (funext fun i ↦ by
              let y : (bimOf (TwistCol.module F_C.K)).rightModule.M :=
                (⟨fun k ↦ if hk : wt k = K then (q ⟨k, hk⟩).1 else 0, fun k ↦ by
                  dsimp only; split_ifs with hk
                  · exact (q ⟨k, hk⟩).2
                  · exact mul_zero _⟩ : TwistCol.sub F_C.K)
              have hr : TwistCol.ent F_C.K (rightMulLin _ a.unop y) i =
                  TwistCol.ent F_C.K y i * Env.pt C.toDGA 1 a.unop := by
                rw [bimOf_rightMul]; rfl
              change (if h : wt i = K then (q ⟨i, h⟩).1 * (tensorIncludeRightHom _ _).toAlgebraHom a.unop else 0) =
                TwistCol.ent F_C.K (SquareZeroExtCarrier.leftAct 0 0 + rightMulLin _ a.unop y) i
              rw [SquareZeroExtCarrier.leftAct_zero_left, zero_add, hr, Env.includeRight_eq]
              dsimp only [y, TwistCol.ent]; split_ifs <;> simp))) }
      exact kProj_of_rightSplitSES f g sK sQ (fun n x hx ↦ htr_mem K n x.1 hx)
        (fun n q hq ↦ ⟨Submodule.zero_mem _, fun i ↦ by
          change (if h : wt i = K then _ else 0) ∈ _
          split_ifs with hi
          · exact hq ⟨i, hi⟩
          · exact Submodule.zero_mem _⟩)
        (fun x ↦ Subtype.ext x.2)
        (fun q ↦ funext fun c ↦ Subtype.ext (by
          change (if h : wt c.1 = K then _ else 0) = (q c).1; exact dite_eq_left c.2))
        (fun x ↦ Subtype.ext (SquareZeroExtCarrier.ext (add_zero _)
          (TwistCol.ent_ext F_C.K (funext fun i ↦ by
            change (if wt i < K then TwistCol.ent F_C.K x.1.snd i else 0) +
              (if h : wt i = K then TwistCol.ent F_C.K x.1.snd i else 0) = _
            by_cases h1 : wt i < K
            · rw [ite_eq_left h1, dite_eq_right (by omega), add_zero]
            · by_cases h2 : wt i = K
              · rw [ite_eq_right h1, dite_eq_left h2, zero_add]
              · rw [ite_eq_right h1, dite_eq_right h2, add_zero]
                exact ((htr_eq _ _).mp x.2 i (by omega)).symm))))
        ih (kProj_piDGMod Q hQ)
  let M := 1 + Finset.univ.sup wt
  exact kProj_of_iso (dgModIsoOfEquiv (M := F M) (N := BC)
    { toFun := { toFun := fun x ↦ x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
    { toFun := fun x ↦ ⟨x, (htr_eq M x).mpr fun i hi ↦
        absurd hi (by have := Finset.le_sup (f := wt) (Finset.mem_univ i); omega)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ ↦ rfl) (fun _ ↦ rfl)) (hF M)

section TwistExt

variable {A₀ A : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {e₀ : Fin n → A₀.A}
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Single `i`-th summand `(M e_{vL i}) ⊗_R (ρ(e_{vR i}) A)[-d_i]`. -/
def teCell (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A) (M : DifferentialGradedModule.{0, 0, 0} A₀) (i : ι) :
    DifferentialGradedModule.{0, 0, 0} A :=
  extG (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _))
    ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
      (by rw [← ρ.map_d, he_d, map_zero])).shift (-F.K.deg i))

/-- Untwisted `Env.E A₀`-action `teCell i → teCell j` sending `pt r s` and `m ⊗ y` to
`(m · tw d_j r · e_{vL j}) ⊗ (ρ(e_{vR j} s) y)`. -/
def teDelta0 (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (he_i : ∀ v, e₀ v * e₀ v = e₀ v) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (j i : ι) :
    (Env.E A₀).A →ₗ[R] (teCell he_m he_d F ρ M i).M →ₗ[R] (teCell he_m he_d F ρ M j).M :=
  let mkM (r : A₀.A) (m : (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M) :
      (idemCorner M (e₀ (F.vL j)) (he_m _) (he_d _)).M :=
    ⟨op (Env.tw A₀ (F.K.deg j) r * e₀ (F.vL j)) • m.1, by
      change op (e₀ (F.vL j)) • op _ • m.1 = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩
  let mkY (s : A₀.A) (y : ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) _ _).shift (-F.K.deg i)).M) :
      ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR j))) _ _).shift (-F.K.deg j)).M :=
    ⟨ρ.toAlgebraHom (e₀ (F.vR j) * s) * y.1, by
      change ρ.toAlgebraHom (e₀ (F.vR j)) * _ = _
      rw [← mul_assoc, ← map_mul, ← mul_assoc, he_i]⟩
  let f (r s : A₀.A) : (teCell he_m he_d F ρ M i).M →ₗ[R] (teCell he_m he_d F ρ M j).M :=
    TensorProduct.lift (LinearMap.mk₂ R (fun m y ↦ mkM r m ⊗ₜ[R] mkY s y)
      (fun _ _ _ ↦ by rw [← TensorProduct.add_tmul]; congr 1; exact Subtype.ext (smul_add _ _ _))
      (fun c _ _ ↦ by rw [TensorProduct.smul_tmul']; congr 1; exact Subtype.ext (smul_comm _ c _))
      (fun _ _ _ ↦ by rw [← TensorProduct.tmul_add]; congr 1; exact Subtype.ext (mul_add _ _ _))
      (fun c _ _ ↦ by rw [← TensorProduct.tmul_smul]; exact congrArg (_ ⊗ₜ[R] ·) (Subtype.ext (mul_smul_comm c _ _))))
  Env.liftE A₀ (LinearMap.mk₂ R f
    (fun r₁ r₂ s ↦ TensorProduct.ext' fun m y ↦ by
      change mkM (r₁ + r₂) m ⊗ₜ[R] mkY s y = mkM r₁ m ⊗ₜ[R] mkY s y + mkM r₂ m ⊗ₜ[R] mkY s y
      rw [← TensorProduct.add_tmul]
      exact congrArg (· ⊗ₜ[R] mkY s y) (Subtype.ext (by
        change op (Env.tw A₀ _ (r₁ + r₂) * _) • m.1 = op _ • m.1 + op _ • m.1
        rw [map_add, add_mul, MulOpposite.op_add, add_smul])))
    (fun c r s ↦ TensorProduct.ext' fun m y ↦ by
      change mkM (c • r) m ⊗ₜ[R] mkY s y = c • (mkM r m ⊗ₜ[R] mkY s y)
      rw [TensorProduct.smul_tmul']
      exact congrArg (· ⊗ₜ[R] mkY s y) (Subtype.ext (by
        change op (Env.tw A₀ _ (c • r) * _) • m.1 = c • op _ • m.1
        rw [map_smul, smul_mul_assoc, op_smul, smul_assoc])))
    (fun r s₁ s₂ ↦ TensorProduct.ext' fun m y ↦ by
      change mkM r m ⊗ₜ[R] mkY (s₁ + s₂) y = mkM r m ⊗ₜ[R] mkY s₁ y + mkM r m ⊗ₜ[R] mkY s₂ y
      rw [← TensorProduct.tmul_add]
      exact congrArg (mkM r m ⊗ₜ[R] ·) (Subtype.ext (by
        change ρ.toAlgebraHom (_ * (s₁ + s₂)) * y.1 = _ + _; rw [mul_add, map_add, add_mul])))
    (fun c r s ↦ TensorProduct.ext' fun m y ↦ by
      change mkM r m ⊗ₜ[R] mkY (c • s) y = c • (mkM r m ⊗ₜ[R] mkY s y)
      rw [← TensorProduct.tmul_smul]
      exact congrArg (mkM r m ⊗ₜ[R] ·) (Subtype.ext (by
        change ρ.toAlgebraHom (_ * (c • s)) * y.1 = c • _; rw [mul_smul_comm, map_smul, smul_mul_assoc]))))

lemma teDelta0_pt (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (he_i : ∀ v, e₀ v * e₀ v = e₀ v) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (j i : ι) (r s : A₀.A) (m y) :
    teDelta0 he_m he_d he_i F ρ M j i (Env.pt A₀ r s) (m ⊗ₜ[R] y) =
      (⟨op (Env.tw A₀ (F.K.deg j) r * e₀ (F.vL j)) • m.1, by
          change op (e₀ (F.vL j)) • op _ • m.1 = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ :
        (idemCorner M (e₀ (F.vL j)) (he_m _) (he_d _)).M) ⊗ₜ[R]
      (⟨ρ.toAlgebraHom (e₀ (F.vR j) * s) * y.1, by
          change ρ.toAlgebraHom (e₀ (F.vR j)) * _ = _; rw [← mul_assoc, ← map_mul, ← mul_assoc, he_i]⟩ :
        ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR j))) _ _).shift (-F.K.deg j)).M) := by
  dsimp only [teDelta0]; rw [Env.liftE_pt]; rfl

/-- Twisted (with `fdParity M` on the left factor) off-diagonal action `teCell i → teCell j`. -/
def tePar (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A) (M : DifferentialGradedModule.{0, 0, 0} A₀) (i : ι) :
    (teCell he_m he_d F ρ M i).M →ₗ[R] (teCell he_m he_d F ρ M i).M :=
  TensorProduct.map (fdParity (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _))) LinearMap.id

def teDelta (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (he_i : ∀ v, e₀ v * e₀ v = e₀ v) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (j i : ι) (u : (Env.E A₀).A) :
    (teCell he_m he_d F ρ M i).M →ₗ[R] (teCell he_m he_d F ρ M j).M :=
  (teDelta0 he_m he_d he_i F ρ M j i u).comp (tePar he_m he_d F ρ M i)

lemma teDelta0_smul (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (j i : ι) (u : (Env.E A₀).A) (x) (a : A.A) :
    teDelta0 he_m he_d he_i F ρ M j i u (op a • x) =
      op a • teDelta0 he_m he_d he_i F ρ M j i u x := by
  induction u using Env.induction_pt A₀ with
  | h0 => simp [smul_zero]
  | hadd _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, smul_add, h1, h2]
  | hpt _ _ r s _ _ =>
    induction x using TensorProduct.induction_on with
    | zero => simp [smul_zero]
    | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
    | tmul m y =>
      have h1 := extG_op_smul_tmul (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _))
        ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
          (by rw [← ρ.map_d, he_d, map_zero])).shift (-F.K.deg i)) a m y
      change teDelta0 _ _ _ _ _ _ j i (Env.pt A₀ r s)
        (op a • (show (teCell he_m he_d F ρ M i).M from m ⊗ₜ[R] y)) = _
      rw [h1, teDelta0_pt, teDelta0_pt]
      have h2 := extG_op_smul_tmul (idemCorner M (e₀ (F.vL j)) (he_m _) (he_d _))
        ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR j))) (ρ.map_grading 0 _ (he_m _))
          (by rw [← ρ.map_d, he_d, map_zero])).shift (-F.K.deg j)) a
        ⟨op (Env.tw A₀ (F.K.deg j) r * e₀ (F.vL j)) • m.1, by
          change op (e₀ (F.vL j)) • op _ • m.1 = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩
        ⟨ρ.toAlgebraHom (e₀ (F.vR j) * s) * y.1, by
          change ρ.toAlgebraHom (e₀ (F.vR j)) * _ = _; rw [← mul_assoc, ← map_mul, ← mul_assoc, he_i]⟩
      exact (congrArg (_ ⊗ₜ[R] ·) (Subtype.ext (mul_assoc _ y.1 a).symm)).trans h2.symm

lemma teDelta_smul (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (j i : ι) (u : (Env.E A₀).A) (x) (a : A.A) :
    teDelta he_m he_d he_i F ρ M j i u (op a • x) =
      op a • teDelta he_m he_d he_i F ρ M j i u x := by
  have hp : ∀ z, tePar he_m he_d F ρ M i (op a • z) = op a • tePar he_m he_d F ρ M i z := fun z ↦ by
    induction z using TensorProduct.induction_on with
    | zero => simp [smul_zero]
    | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
    | tmul m y =>
      have h1 := extG_op_smul_tmul (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _))
        ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
          (by rw [← ρ.map_d, he_d, map_zero])).shift (-F.K.deg i)) a m y
      change tePar _ _ _ _ _ i (op a • (show (teCell he_m he_d F ρ M i).M from m ⊗ₜ[R] y)) = _
      rw [h1]; exact (extG_op_smul_tmul _ _ a (fdParity _ m) y).symm
  change teDelta0 he_m he_d he_i F ρ M j i u (tePar he_m he_d F ρ M i (op a • x)) = _
  rw [hp, teDelta0_smul]; rfl

lemma teDelta_mem (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (j i : ι) {u : (Env.E A₀).A}
    (hu : u ∈ (Env.E A₀).grading (F.K.deg i - F.K.deg j + 1)) (m : ℤ) (x)
    (hx : x ∈ (teCell he_m he_d F ρ M i).grading m) :
    teDelta he_m he_d he_i F ρ M j i u x ∈ (teCell he_m he_d F ρ M j).grading (m + 1) := by
  change u ∈ tensorProductGrading (oppAlgebra A₀) A₀ _ at hu
  refine Submodule.span_induction (p := fun z _ ↦ teDelta he_m he_d he_i F ρ M j i z x ∈ _) ?_
    (by simp [teDelta]) (fun _ _ _ _ h1 h2 ↦ by
      change teDelta0 _ _ _ _ _ _ j i (_ + _) _ ∈ _; rw [map_add, LinearMap.add_apply]; exact add_mem h1 h2)
    (fun c _ _ h ↦ by
      change teDelta0 _ _ _ _ _ _ j i (c • _) _ ∈ _; rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h) hu
  rintro _ ⟨a, b, r', s, hr', hs, hab, rfl⟩
  obtain ⟨r, rfl⟩ := (Env.lo A₀).surjective r'
  have hr : r ∈ A₀.grading a := by
    have := ((opposite R A₀).mem_grading_iff a (Env.lo A₀ r)).mp hr'; rwa [Env.equiv_lo] at this
  refine Submodule.span_induction (p := fun z _ ↦ teDelta he_m he_d he_i F ρ M j i (Env.pt A₀ r s) z ∈
      (teCell he_m he_d F ρ M j).grading (m + 1))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
    (fun c _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) hx
  rintro _ ⟨p, q, mv, yv, hmv, hyv, hpq, rfl⟩
  change teDelta0 he_m he_d he_i F ρ M j i (Env.pt A₀ r s) (fdParity _ mv ⊗ₜ[R] yv) ∈ _
  rw [teDelta0_pt]
  refine Submodule.subset_span ⟨p + a, b + (q + -F.K.deg i) + F.K.deg j, _, _, ?_, ?_, by omega, rfl⟩
  · change op (Env.tw A₀ (F.K.deg j) r * e₀ (F.vL j)) • (fdParity _ mv).1 ∈ M.grading (p + a)
    rw [fdParity_of_mem _ hmv, Env.tw_of_mem A₀ _ hr, smul_mul_assoc,
      show op (((a * F.K.deg j).negOnePow : ℤ) • (r * e₀ (F.vL j))) =
        ((a * F.K.deg j).negOnePow : ℤ) • op (r * e₀ (F.vL j)) from rfl,
      smul_assoc, show ((p.negOnePow : ℤ) • mv).1 = (p.negOnePow : ℤ) • mv.1 from rfl,
      smul_comm (op (r * e₀ (F.vL j))) (p.negOnePow : ℤ)]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.smul_of_tower_mem _ _ (M.mem_grading_congr (by omega)
      (M.smul_mem p (a + 0) mv.1 (r * e₀ (F.vL j)) hmv (SetLike.mul_mem_graded hr (he_m _)))))
  · change ρ.toAlgebraHom (e₀ (F.vR j) * s) * yv.1 ∈ A.grading (b + (q + -F.K.deg i) + F.K.deg j + -F.K.deg j)
    exact (show 0 + b + (q + -F.K.deg i) = b + (q + -F.K.deg i) + F.K.deg j + -F.K.deg j by omega) ▸
      SetLike.mul_mem_graded (ρ.map_grading _ _ (SetLike.mul_mem_graded (he_m _) hs)) hyv

lemma teDelta_comp (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (j i l : ι) {u : (Env.E A₀).A}
    (hu : u ∈ (Env.E A₀).grading (F.K.deg i - F.K.deg j + 1)) (v : (Env.E A₀).A) (x) :
    teDelta he_m he_d he_i F ρ M j i u (teDelta he_m he_d he_i F ρ M i l v x) =
      teDelta0 he_m he_d he_i F ρ M j l (u * (F.K.f i * v)) x := by
  change u ∈ tensorProductGrading (oppAlgebra A₀) A₀ _ at hu
  refine Submodule.span_induction (p := fun z _ ↦ teDelta _ _ _ _ _ _ j i z (teDelta _ _ _ _ _ _ i l v x) =
      teDelta0 _ _ _ _ _ _ j l (z * (F.K.f i * v)) x) ?_ (by simp [teDelta])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [teDelta, LinearMap.comp_apply, map_add, LinearMap.add_apply, add_mul]
      exact congrArg₂ (· + ·) h1 h2)
    (fun c _ _ h ↦ by
      simp only [teDelta, LinearMap.comp_apply, map_smul, LinearMap.smul_apply, smul_mul_assoc]
      dsimp only [teDelta, LinearMap.comp_apply] at h; exact congrArg (c • ·) h) hu
  rintro _ ⟨a₁, b₁, r₁', s₁, hr₁', hs₁, hab₁, rfl⟩
  obtain ⟨r₁, rfl⟩ := (Env.lo A₀).surjective r₁'
  have hr₁ : r₁ ∈ A₀.grading a₁ := by
    have := ((opposite R A₀).mem_grading_iff a₁ (Env.lo A₀ r₁)).mp hr₁'; rwa [Env.equiv_lo] at this
  induction v using Env.induction_pt A₀ with
  | h0 => simp [teDelta]
  | hadd _ _ h1 h2 =>
    simp only [teDelta, LinearMap.comp_apply, map_add, LinearMap.add_apply, mul_add]
    exact congrArg₂ (· + ·) h1 h2
  | hpt a₂ b₂ r₂ s₂ hr₂ hs₂ =>
    induction x using TensorProduct.induction_on with
    | zero => simp [teDelta]
    | add _ _ h1 h2 => simp only [map_add, h1, h2]
    | tmul mv yv =>
      induction mv using DirectSum.Decomposition.inductionOn
          (idemCorner M (e₀ (F.vL l)) (he_m _) (he_d _)).grading with
      | zero => simp [teDelta]
      | add _ _ h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
      | @homogeneous p mv =>
        have hmr₂ : (⟨op (Env.tw A₀ (F.K.deg i) r₂ * e₀ (F.vL i)) • mv.1.1, by
            change op (e₀ (F.vL i)) • op _ • mv.1.1 = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ :
            (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M) ∈
            (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).grading (p + a₂) := by
          change op (Env.tw A₀ (F.K.deg i) r₂ * e₀ (F.vL i)) • mv.1.1 ∈ M.grading (p + a₂)
          rw [Env.tw_of_mem A₀ _ hr₂, smul_mul_assoc,
            show op (((a₂ * F.K.deg i).negOnePow : ℤ) • (r₂ * e₀ (F.vL i))) =
              ((a₂ * F.K.deg i).negOnePow : ℤ) • op (r₂ * e₀ (F.vL i)) from rfl, smul_assoc]
          exact Submodule.smul_of_tower_mem _ _ (M.mem_grading_congr (by omega)
            (M.smul_mem p (a₂ + 0) mv.1.1 _ mv.2 (SetLike.mul_mem_graded hr₂ (he_m _))))
        change teDelta0 he_m he_d he_i F ρ M j i (Env.pt A₀ r₁ s₁)
            (tePar he_m he_d F ρ M i (teDelta0 he_m he_d he_i F ρ M i l (Env.pt A₀ r₂ s₂)
              (fdParity _ mv.1 ⊗ₜ[R] yv))) =
          teDelta0 he_m he_d he_i F ρ M j l (Env.pt A₀ r₁ s₁ * (F.K.f i * Env.pt A₀ r₂ s₂)) (mv.1 ⊗ₜ[R] yv)
        rw [fdParity_of_mem _ mv.2, ← TensorProduct.smul_tmul', map_zsmul, map_zsmul, map_zsmul,
          teDelta0_pt, F.f_eq i, Env.pt_mul_of_zero A₀ (he_m _) (he_m _),
          Env.pt_mul A₀ hr₁ hs₁ (by simpa using SetLike.mul_mem_graded hr₂ (he_m _))
            (by simpa using SetLike.mul_mem_graded (he_m _) hs₂),
          Units.smul_def, map_zsmul, LinearMap.smul_apply, teDelta0_pt]
        change (p.negOnePow : ℤ) • teDelta0 he_m he_d he_i F ρ M j i (Env.pt A₀ r₁ s₁)
            (fdParity _ ⟨_, _⟩ ⊗ₜ[R] _) = _
        rw [fdParity_of_mem _ hmr₂, ← TensorProduct.smul_tmul', map_zsmul, teDelta0_pt]
        have hr21 : r₂ * e₀ (F.vL i) * r₁ ∈ A₀.grading (a₂ + a₁) :=
          (show a₂ + 0 + a₁ = a₂ + a₁ by omega) ▸
            SetLike.mul_mem_graded (SetLike.mul_mem_graded hr₂ (he_m _)) hr₁
        have h1 : (⟨op (Env.tw A₀ (F.K.deg j) r₁ * e₀ (F.vL j)) •
              op (Env.tw A₀ (F.K.deg i) r₂ * e₀ (F.vL i)) • mv.1.1, by
                change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ :
              (idemCorner M (e₀ (F.vL j)) (he_m _) (he_d _)).M) =
            ((a₁ * F.K.deg j).negOnePow : ℤ) • ((a₂ * F.K.deg i).negOnePow : ℤ) •
              ⟨op (r₂ * e₀ (F.vL i) * r₁ * e₀ (F.vL j)) • mv.1.1, by
                change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ := by
          apply Subtype.ext
          change op (Env.tw A₀ (F.K.deg j) r₁ * e₀ (F.vL j)) •
              op (Env.tw A₀ (F.K.deg i) r₂ * e₀ (F.vL i)) • mv.1.1 =
            ((a₁ * F.K.deg j).negOnePow : ℤ) • ((a₂ * F.K.deg i).negOnePow : ℤ) •
              op (r₂ * e₀ (F.vL i) * r₁ * e₀ (F.vL j)) • mv.1.1
          rw [Env.tw_of_mem A₀ _ hr₁, Env.tw_of_mem A₀ _ hr₂]
          simp only [smul_mul_assoc, show ∀ (c : ℤ) (a : A₀.A), op (c • a) = c • op a from fun _ _ ↦ rfl,
            smul_assoc, smul_comm (op (r₁ * e₀ (F.vL j))), ← mul_smul, ← op_mul, mul_assoc]
        have h2 : (⟨op (Env.tw A₀ (F.K.deg j) (r₂ * e₀ (F.vL i) * r₁) * e₀ (F.vL j)) •
              mv.1.1, by
                change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ : (idemCorner M (e₀ (F.vL j)) (he_m _) (he_d _)).M) =
            (((a₂ + a₁) * F.K.deg j).negOnePow : ℤ) •
              ⟨op (r₂ * e₀ (F.vL i) * r₁ * e₀ (F.vL j)) • mv.1.1, by
                change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ := by
          apply Subtype.ext
          change op (Env.tw A₀ (F.K.deg j) (r₂ * e₀ (F.vL i) * r₁) * e₀ (F.vL j)) • mv.1.1 =
            (((a₂ + a₁) * F.K.deg j).negOnePow : ℤ) • _
          rw [Env.tw_of_mem A₀ _ hr21, smul_mul_assoc,
            show ∀ (c : ℤ) (a : A₀.A), op (c • a) = c • op a from fun _ _ ↦ rfl, smul_assoc]
        have hY : (⟨ρ.toAlgebraHom (e₀ (F.vR j) * s₁) * (ρ.toAlgebraHom (e₀ (F.vR i) * s₂) * yv.1), by
              change ρ.toAlgebraHom _ * (_ * _) = _
              rw [← mul_assoc (ρ.toAlgebraHom (e₀ (F.vR j))), ← map_mul, ← mul_assoc (e₀ (F.vR j)), he_i]⟩ :
              ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR j))) _ _).shift (-F.K.deg j)).M) =
            ⟨ρ.toAlgebraHom (e₀ (F.vR j) * (s₁ * (e₀ (F.vR i) * s₂))) * yv.1, by
              change ρ.toAlgebraHom _ * (_ * _) = _
              rw [← mul_assoc (ρ.toAlgebraHom (e₀ (F.vR j))), ← map_mul, ← mul_assoc (e₀ (F.vR j)), he_i]⟩ :=
          Subtype.ext (by
            change ρ.toAlgebraHom _ * (ρ.toAlgebraHom _ * yv.1) = ρ.toAlgebraHom _ * yv.1
            rw [← mul_assoc (ρ.toAlgebraHom _), ← map_mul, mul_assoc])
        rw [h1, h2]
        simp only [← TensorProduct.smul_tmul', smul_smul, ← fte_negOnePow_add]
        refine congrArg₂ (· • ·) (env_negOnePow_val_eq ⟨p, by
            have := congrArg (· * a₂) hab₁; ring_nf at this ⊢; linarith⟩)
          (congrArg (_ ⊗ₜ[R] ·) hY)

lemma teDelta_leibniz (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (j l : ι) {u : (Env.E A₀).A}
    (hu : u ∈ (Env.E A₀).grading (F.K.deg l - F.K.deg j + 1)) (x) :
    (teCell he_m he_d F ρ M j).d (teDelta he_m he_d he_i F ρ M j l u x) +
      teDelta he_m he_d he_i F ρ M j l u ((teCell he_m he_d F ρ M l).d x) =
      ((F.K.deg j).negOnePow : ℤ) • teDelta0 he_m he_d he_i F ρ M j l ((Env.E A₀).d u) x := by
  change u ∈ tensorProductGrading (oppAlgebra A₀) A₀ _ at hu
  refine Submodule.span_induction (p := fun z _ ↦ (teCell _ _ _ _ _ j).d (teDelta _ _ _ _ _ _ j l z x) +
      teDelta _ _ _ _ _ _ j l z ((teCell _ _ _ _ _ l).d x) =
      ((F.K.deg j).negOnePow : ℤ) • teDelta0 _ _ _ _ _ _ j l ((Env.E A₀).d z) x)
    ?_ (by simp [teDelta])
    (fun _ _ _ _ h1 h2 ↦ by
      change (teCell _ _ _ _ _ j).d (teDelta0 _ _ _ _ _ _ j l (_ + _) _ ) +
        teDelta0 _ _ _ _ _ _ j l (_ + _) _ = ((F.K.deg j).negOnePow : ℤ) • teDelta0 _ _ _ _ _ _ j l _ _
      simp only [map_add, LinearMap.add_apply, smul_add]
      change (teCell _ _ _ _ _ j).d (teDelta _ _ _ _ _ _ j l _ x) +
          (teCell _ _ _ _ _ j).d (teDelta _ _ _ _ _ _ j l _ x) +
        (teDelta _ _ _ _ _ _ j l _ _ + teDelta _ _ _ _ _ _ j l _ _) = _
      rw [show ∀ u₁ u₂ v₁ v₂ : (teCell he_m he_d F ρ M j).M,
          (u₁ + u₂) + (v₁ + v₂) = (u₁ + v₁) + (u₂ + v₂) from fun _ _ _ _ ↦ by abel, h1, h2])
    (fun c _ _ h ↦ by
      dsimp only [teDelta, LinearMap.comp_apply] at h ⊢
      simp only [map_smul, LinearMap.smul_apply, ← smul_add, h, smul_comm c]) hu
  rintro _ ⟨a, b, r', s, hr', hs, hab, rfl⟩
  obtain ⟨r, rfl⟩ := (Env.lo A₀).surjective r'
  have hr : r ∈ A₀.grading a := by
    have := ((opposite R A₀).mem_grading_iff a (Env.lo A₀ r)).mp hr'; rwa [Env.equiv_lo] at this
  induction x using TensorProduct.induction_on with
  | zero => simp [teDelta]
  | add _ _ h1 h2 =>
    simp only [map_add, smul_add]; rw [← h1, ← h2]; abel
  | tmul mv yv =>
    induction mv using DirectSum.Decomposition.inductionOn
        (idemCorner M (e₀ (F.vL l)) (he_m _) (he_d _)).grading with
    | zero => simp [teDelta]
    | add _ _ h1 h2 => simp only [TensorProduct.add_tmul, map_add, smul_add]; rw [← h1, ← h2]; abel
    | @homogeneous p mv =>
      induction yv using DirectSum.Decomposition.inductionOn
          ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR l))) (ρ.map_grading 0 _ (he_m _))
            (by rw [← ρ.map_d, he_d, map_zero])).shift (-F.K.deg l)).grading with
      | zero => simp [teDelta]
      | add _ _ h1 h2 => simp only [TensorProduct.tmul_add, map_add, smul_add]; rw [← h1, ← h2]; abel
      | @homogeneous q yv =>
        let L := fun k ↦ idemCorner M (e₀ (F.vL k)) (he_m _) (he_d _)
        let P := fun k ↦ (idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR k))) (ρ.map_grading 0 _ (he_m _))
          (by rw [← ρ.map_d, he_d, map_zero])).shift (-F.K.deg k)
        let mkM : A₀.A → M.M → (L j).M := fun r₀ z ↦ ⟨op (r₀ * e₀ (F.vL j)) • z, by
          change op _ • op _ • z = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩
        let mkY : A₀.A → A.A → (P j).M := fun s₀ z ↦ ⟨ρ.toAlgebraHom (e₀ (F.vR j) * s₀) * z, by
          change ρ.toAlgebraHom _ * _ = _; rw [← mul_assoc, ← map_mul, ← mul_assoc, he_i]⟩
        have hmr_m : mkM r mv.1.1 ∈ (L j).grading (p + a) :=
          M.mem_grading_congr (by omega) (M.smul_mem p (a + 0) mv.1.1 _ mv.2
            (SetLike.mul_mem_graded hr (he_m _)))
        have hdmr : (L j).d (mkM r mv.1.1) = mkM r (M.d mv.1.1) + (p.negOnePow : ℤ) • mkM (A₀.d r) mv.1.1 := by
          apply Subtype.ext
          change M.d (op (r * e₀ (F.vL j)) • mv.1.1) = op _ • M.d mv.1.1 + (p.negOnePow : ℤ) • op _ • mv.1.1
          rw [M.leibniz p (a + 0) mv.1.1 _ mv.2 (SetLike.mul_mem_graded hr (he_m _)),
            A₀.leibniz a 0 r _ hr (he_m _), he_d, mul_zero, smul_zero, add_zero]
        have hdsy : (P j).d (mkY s yv.1.1) =
            ((F.K.deg j).negOnePow : ℤ) • (mkY (A₀.d s) yv.1.1 + (b.negOnePow : ℤ) • mkY s (A.d yv.1.1)) := by
          apply Subtype.ext
          change ((-F.K.deg j).negOnePow : ℤ) • A.d (ρ.toAlgebraHom (e₀ (F.vR j) * s) * yv.1.1) =
            ((F.K.deg j).negOnePow : ℤ) • (ρ.toAlgebraHom (e₀ (F.vR j) * A₀.d s) * yv.1.1 +
              (b.negOnePow : ℤ) • (ρ.toAlgebraHom (e₀ (F.vR j) * s) * A.d yv.1.1))
          rw [fte_negOnePow_neg, A.leibniz (0 + b) (q + -F.K.deg l) _ yv.1.1
            (ρ.map_grading _ _ (SetLike.mul_mem_graded (he_m _) hs)) yv.2, zero_add,
            ← ρ.map_d, A₀.leibniz 0 b _ s (he_m _) hs, he_d, zero_mul, zero_add,
            Int.negOnePow_zero, Units.val_one, one_zsmul]
        have hpt0 : ∀ {c : ℤ} {r₀ : A₀.A} (hr₀ : r₀ ∈ A₀.grading c) (s₀ : A₀.A) (z : (L l).M) (w : (P l).M),
            teDelta0 he_m he_d he_i F ρ M j l (Env.pt A₀ r₀ s₀) (z ⊗ₜ[R] w) =
              ((c * F.K.deg j).negOnePow : ℤ) • (mkM r₀ z.1 ⊗ₜ[R] mkY s₀ w.1) := by
          intro c r₀ hr₀ s₀ z w
          rw [teDelta0_pt, TensorProduct.smul_tmul']
          refine congrArg (· ⊗ₜ[R] mkY s₀ w.1) (Subtype.ext ?_)
          change op (Env.tw A₀ (F.K.deg j) r₀ * e₀ (F.vL j)) • z.1 =
            ((c * F.K.deg j).negOnePow : ℤ) • op (r₀ * e₀ (F.vL j)) • z.1
          rw [Env.tw_of_mem A₀ _ hr₀, smul_mul_assoc,
            show op (((c * F.K.deg j).negOnePow : ℤ) • (r₀ * e₀ (F.vL j))) =
              ((c * F.K.deg j).negOnePow : ℤ) • op (r₀ * e₀ (F.vL j)) from rfl, smul_assoc]
        have hdy_l : (P l).d yv.1 = ((F.K.deg l).negOnePow : ℤ) • ⟨A.d yv.1.1, by
            change ρ.toAlgebraHom (e₀ (F.vR l)) * A.d yv.1.1 = A.d yv.1.1
            have h0 : A.d (ρ.toAlgebraHom (e₀ (F.vR l))) * yv.1.1 = 0 :=
              (congrArg (· * yv.1.1) ((ρ.map_d _).symm.trans (by rw [he_d, map_zero]))).trans (zero_mul _)
            have hlb := A.leibniz 0 (q + -F.K.deg l) (ρ.toAlgebraHom (e₀ (F.vR l))) yv.1.1
              (ρ.map_grading 0 _ (he_m (F.vR l))) yv.2
            have hlb' : A.d yv.1.1 = ρ.toAlgebraHom (e₀ (F.vR l)) * A.d yv.1.1 := by
              calc A.d yv.1.1 = A.d (ρ.toAlgebraHom (e₀ (F.vR l)) * yv.1.1) := congrArg A.d yv.1.2.symm
                _ = 0 + (1 : ℤ) • (ρ.toAlgebraHom (e₀ (F.vR l)) * A.d yv.1.1) := by
                    simpa [h0] using hlb
                _ = _ := by simp
            exact hlb'.symm⟩ :=
          Subtype.ext (by
            change ((-F.K.deg l).negOnePow : ℤ) • A.d yv.1.1 = ((F.K.deg l).negOnePow : ℤ) • A.d yv.1.1
            rw [fte_negOnePow_neg])
        have hLHS1 : (teCell he_m he_d F ρ M j).d (teDelta he_m he_d he_i F ρ M j l
              (Env.pt A₀ r s) (mv.1 ⊗ₜ[R] yv.1)) =
            ((p + a * F.K.deg j).negOnePow : ℤ) • (mkM r (M.d mv.1.1) ⊗ₜ[R] mkY s yv.1.1) +
            ((a * F.K.deg j).negOnePow : ℤ) • (mkM (A₀.d r) mv.1.1 ⊗ₜ[R] mkY s yv.1.1) +
            ((a * F.K.deg j + a + F.K.deg j).negOnePow : ℤ) • (mkM r mv.1.1 ⊗ₜ[R] mkY (A₀.d s) yv.1.1) +
            ((a * F.K.deg j + F.K.deg l + 1).negOnePow : ℤ) • (mkM r mv.1.1 ⊗ₜ[R] mkY s (A.d yv.1.1)) := by
          change (teCell he_m he_d F ρ M j).d (teDelta0 he_m he_d he_i F ρ M j l (Env.pt A₀ r s)
            (fdParity _ mv.1 ⊗ₜ[R] yv.1)) = _
          rw [fdParity_of_mem _ mv.2, ← TensorProduct.smul_tmul', map_zsmul, map_zsmul,
            hpt0 hr s mv.1 yv.1, map_zsmul]
          dsimp only [teCell] at *
          rw [extG_d_tmul (L j) (P j) hmr_m, hdmr, hdsy]
          simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
            TensorProduct.tmul_smul, smul_add, smul_smul, ← fte_negOnePow_add, add_assoc]
          have hs2 : ((p + (a * F.K.deg j + p)).negOnePow : ℤ) = (a * F.K.deg j).negOnePow :=
            env_negOnePow_val_eq ⟨p, by ring⟩
          have hs3 : ((p + (a * F.K.deg j + (p + (a + F.K.deg j)))).negOnePow : ℤ) =
              (a * F.K.deg j + (a + F.K.deg j)).negOnePow := env_negOnePow_val_eq ⟨p, by ring⟩
          have hs4 : ((p + (a * F.K.deg j + (p + (a + (F.K.deg j + b))))).negOnePow : ℤ) =
              (a * F.K.deg j + (F.K.deg l + 1)).negOnePow :=
            env_negOnePow_val_eq ⟨p, by omega⟩
          rw [hs2, hs3, hs4]
        have hLHS2 : teDelta he_m he_d he_i F ρ M j l (Env.pt A₀ r s)
              ((teCell he_m he_d F ρ M l).d (mv.1 ⊗ₜ[R] yv.1)) =
            -((p + a * F.K.deg j).negOnePow : ℤ) • (mkM r (M.d mv.1.1) ⊗ₜ[R] mkY s yv.1.1) -
            ((a * F.K.deg j + F.K.deg l + 1).negOnePow : ℤ) • (mkM r mv.1.1 ⊗ₜ[R] mkY s (A.d yv.1.1)) := by
          have hdl : (teCell he_m he_d F ρ M l).d (mv.1 ⊗ₜ[R] yv.1) =
              (L l).d mv.1 ⊗ₜ[R] yv.1 + (p.negOnePow : ℤ) • (mv.1 ⊗ₜ[R] (P l).d yv.1) :=
            extG_d_tmul (L l) (P l) mv.2 yv.1
          rw [hdl, map_add, map_zsmul, hdy_l, TensorProduct.tmul_smul, map_zsmul]
          change teDelta0 he_m he_d he_i F ρ M j l (Env.pt A₀ r s) (fdParity _ ((L l).d mv.1) ⊗ₜ[R] yv.1) +
            (p.negOnePow : ℤ) • ((F.K.deg l).negOnePow : ℤ) •
              teDelta0 he_m he_d he_i F ρ M j l (Env.pt A₀ r s) (fdParity _ mv.1 ⊗ₜ[R] _) = _
          rw [fdParity_of_mem _ ((L l).d_mem p mv.1 mv.2), fdParity_of_mem _ mv.2,
            ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_zsmul, map_zsmul,
            hpt0 hr s _ yv.1, hpt0 hr s mv.1 _]
          simp only [smul_smul, ← fte_negOnePow_add, sub_eq_add_neg, ← neg_smul, ← fte_negOnePow_succ]
          congr 1
          · exact congrArg (· • _) (env_negOnePow_val_eq ⟨0, by ring⟩)
          · exact congrArg (· • _) (env_negOnePow_val_eq ⟨p - 1, by ring⟩)
        have hRHS : ((F.K.deg j).negOnePow : ℤ) •
              teDelta0 he_m he_d he_i F ρ M j l ((Env.E A₀).d (Env.pt A₀ r s)) (mv.1 ⊗ₜ[R] yv.1) =
            ((a * F.K.deg j).negOnePow : ℤ) • (mkM (A₀.d r) mv.1.1 ⊗ₜ[R] mkY s yv.1.1) +
            ((a * F.K.deg j + a + F.K.deg j).negOnePow : ℤ) • (mkM r mv.1.1 ⊗ₜ[R] mkY (A₀.d s) yv.1.1) := by
          rw [Env.pt_d A₀ hr s, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
            hpt0 (A₀.d_mem a r hr) s mv.1 yv.1, hpt0 hr (A₀.d s) mv.1 yv.1]
          simp only [smul_add, smul_smul, ← fte_negOnePow_add]
          congr 1
          · exact congrArg (· • _) (env_negOnePow_val_eq ⟨F.K.deg j, by ring⟩)
          · exact congrArg (· • _) (env_negOnePow_val_eq ⟨0, by ring⟩)
        change (teCell he_m he_d F ρ M j).d (teDelta he_m he_d he_i F ρ M j l (Env.pt A₀ r s)
            (mv.1 ⊗ₜ[R] yv.1)) + teDelta he_m he_d he_i F ρ M j l (Env.pt A₀ r s)
            ((teCell he_m he_d F ρ M l).d (mv.1 ⊗ₜ[R] yv.1)) =
          ((F.K.deg j).negOnePow : ℤ) •
          teDelta0 he_m he_d he_i F ρ M j l ((Env.E A₀).d (Env.pt A₀ r s)) (mv.1 ⊗ₜ[R] yv.1)
        rw [hLHS1, hLHS2, hRHS, neg_smul]; abel

/-- The twisted extension module `M ⊗_{A₀} K ⊗_{A₀} A` with matrix differential from `F.K.δ`. -/
def twistExtMod (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (he_i : ∀ v, e₀ v * e₀ v = e₀ v) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) : DifferentialGradedModule.{0, 0, 0} A :=
  let base := piDGMod (teCell he_m he_d F ρ M)
  { M := base.M
    grading := base.grading
    smul_mem := base.smul_mem
    d :=
      { toFun := fun x j ↦ (teCell he_m he_d F ρ M j).d (x j) +
          ∑ i, teDelta he_m he_d he_i F ρ M j i (F.K.δ j i) (x i)
        map_add' := fun (x y : ∀ i, (teCell he_m he_d F ρ M i).M) ↦ funext fun j ↦ by
          change (teCell _ _ _ _ _ j).d (x j + y j) + ∑ i, teDelta _ _ _ _ _ _ j i _ (x i + y i) =
            ((teCell _ _ _ _ _ j).d (x j) + ∑ i, teDelta _ _ _ _ _ _ j i _ (x i)) +
              ((teCell _ _ _ _ _ j).d (y j) + ∑ i, teDelta _ _ _ _ _ _ j i _ (y i))
          simp only [map_add, Finset.sum_add_distrib]; abel
        map_smul' := fun r (x : ∀ i, (teCell he_m he_d F ρ M i).M) ↦ funext fun j ↦ by
          change (teCell _ _ _ _ _ j).d (r • x j) + ∑ i, teDelta _ _ _ _ _ _ j i _ (r • x i) =
            r • ((teCell _ _ _ _ _ j).d (x j) + ∑ i, teDelta _ _ _ _ _ _ j i _ (x i))
          simp only [map_smul, Finset.smul_sum, smul_add] }
    d_comp_d := LinearMap.ext fun x ↦ funext fun j ↦ by
      change (teCell _ _ _ _ _ j).d ((teCell _ _ _ _ _ j).d (x j) +
          ∑ l, teDelta _ _ _ _ _ _ j l (F.K.δ j l) (x l)) +
        ∑ i, teDelta _ _ _ _ _ _ j i (F.K.δ j i) ((teCell _ _ _ _ _ i).d (x i) +
          ∑ l, teDelta _ _ _ _ _ _ i l (F.K.δ i l) (x l)) = 0
      simp only [map_add, map_sum, show (teCell _ _ _ _ _ j).d ((teCell _ _ _ _ _ j).d (x j)) = 0 from
        LinearMap.congr_fun (teCell _ _ _ _ _ j).d_comp_d (x j), zero_add, Finset.sum_add_distrib]
      rw [show (∑ l, (teCell _ _ _ _ _ j).d (teDelta _ _ _ _ _ _ j l (F.K.δ j l) (x l))) +
          ((∑ l, teDelta _ _ _ _ _ _ j l (F.K.δ j l) ((teCell _ _ _ _ _ l).d (x l))) +
            ∑ i, ∑ l, teDelta _ _ _ _ _ _ j i (F.K.δ j i) (teDelta _ _ _ _ _ _ i l (F.K.δ i l) (x l))) =
          ∑ l, (((teCell _ _ _ _ _ j).d (teDelta _ _ _ _ _ _ j l (F.K.δ j l) (x l)) +
              teDelta _ _ _ _ _ _ j l (F.K.δ j l) ((teCell _ _ _ _ _ l).d (x l))) +
            ∑ i, teDelta _ _ _ _ _ _ j i (F.K.δ j i) (teDelta _ _ _ _ _ _ i l (F.K.δ i l) (x l))) by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (s := Finset.univ)]; abel]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [teDelta_leibniz he_m he_d he_i F ρ M j l (F.K.δ_mem j l)]
      simp_rw [teDelta_comp he_m he_d he_i F ρ M j _ l (F.K.δ_mem j _), F.K.δ_left]
      rw [add_comm, ← LinearMap.sum_apply, ← map_sum, ← LinearMap.smul_apply, ← map_zsmul,
        ← LinearMap.add_apply, ← map_add, F.K.mc j l, map_zero, LinearMap.zero_apply]
    d_mem := fun n x hx j ↦ add_mem ((teCell _ _ _ _ _ j).d_mem n (x j) (hx j))
      (Submodule.sum_mem _ fun i _ ↦ teDelta_mem he_m he_d he_i F ρ M j i (F.K.δ_mem j i) n (x i) (hx i))
    leibniz := fun n m (x : ∀ i, (teCell he_m he_d F ρ M i).M) a hx ha ↦ funext fun j ↦ by
      change (teCell _ _ _ _ _ j).d (op a • x j) + ∑ i, teDelta _ _ _ _ _ _ j i _ (op a • x i) =
        op a • ((teCell _ _ _ _ _ j).d (x j) + ∑ i, teDelta _ _ _ _ _ _ j i _ (x i)) +
          (n.negOnePow : ℤ) • (op (A.d a) • x j)
      simp only [(teCell _ _ _ _ _ j).leibniz n m (x j) a (hx j) ha, teDelta_smul, smul_add,
        Finset.smul_sum]; abel }

lemma kProj_twistExtMod (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (wt : ι → ℕ)
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀)
    (hM : kProj (groundDGA R) (restrictScalars (baseHom A₀) M)) :
    kProj A (twistExtMod he_m he_d he_i F ρ M) := by
  let TE := twistExtMod he_m he_d he_i F ρ M
  let tr : ℕ → TE.M →ₗ[R] TE.M := fun K ↦
    { toFun := fun x i ↦ if wt i < K then x i else 0
      map_add' := fun x y ↦ funext fun i ↦ by
        change (if wt i < K then x i + y i else 0) =
          (if wt i < K then x i else 0) + (if wt i < K then y i else 0)
        split_ifs <;> [rfl; exact (add_zero _).symm]
      map_smul' := fun r x ↦ funext fun i ↦ by
        change (if wt i < K then r • x i else 0) = r • (if wt i < K then x i else 0)
        split_ifs <;> [rfl; exact (smul_zero _).symm] }
  let FK : ℕ → DifferentialGradedModule.{0, 0, 0} A := fun K ↦
    dgModFixedSub TE (tr K)
      (fun n x hx i ↦ by change (if wt i < K then x i else 0) ∈ _; split_ifs <;> [exact hx i; exact Submodule.zero_mem _])
      (fun x a hx ↦ funext fun i ↦ by
        have h := congrFun hx i; change (if wt i < K then x i else 0) = x i at h
        change (if wt i < K then op a • x i else 0) = op a • x i
        split_ifs with hlt <;> [rfl; (rw [ite_eq_right hlt] at h; rw [← h, smul_zero])])
      (fun x hx ↦ funext fun j ↦ by
        have hxi : ∀ i, K ≤ wt i → x i = 0 := fun i hi ↦ by
          have := congrFun hx i; change (if wt i < K then x i else 0) = x i at this
          rw [ite_eq_right (Nat.not_lt.mpr hi)] at this; exact this.symm
        change (if wt j < K then (TE.d x) j else 0) = (TE.d x) j
        split_ifs with h
        · rfl
        · symm; change (teCell _ _ _ _ _ j).d (x j) + ∑ i, teDelta _ _ _ _ _ _ j i (F.K.δ j i) (x i) = 0
          rw [hxi j (Nat.not_lt.mp h), map_zero, zero_add]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          by_cases hδ : F.K.δ j i = 0
          · rw [hδ, teDelta, map_zero, LinearMap.zero_comp, LinearMap.zero_apply]
          · rw [hxi i (by have := hwt j i hδ; omega), map_zero])
  have hFK : ∀ K, kProj A (FK K) := fun K ↦ by
    induction K with
    | zero =>
      refine (General.leftOrthogonal_acyclic_iff _).2 fun N _ g ↦
        (General.isNullHomotopic_iff_homotopic_zero g).mp ⟨0, fun _ _ _ ↦ Submodule.zero_mem _, fun x ↦ ?_⟩
      have hx0 : x = 0 := Subtype.ext (funext fun i ↦ by
        have h := congrFun x.2 i; change (if wt i < 0 then x.1 i else 0) = x.1 i at h
        rw [ite_eq_right (Nat.not_lt_zero _)] at h; exact h.symm)
      simp [hx0]
    | succ K ih =>
      let κ := {i : ι // wt i = K}
      let Q : κ → DifferentialGradedModule.{0, 0, 0} A := fun c ↦ teCell he_m he_d F ρ M c.1
      have hQ : ∀ c, kProj A (Q c) := fun c ↦ kProj_extG
        (kProj_idemCorner M _ (he_m _) (he_d _) (he_i _) hM)
        (kProj_shift (kProj_idemRightProj A _ (ρ.map_grading 0 _ (he_m _))
          (by rw [← ρ.map_d, he_d, map_zero]) (by rw [← map_mul, he_i])) (-F.K.deg c.1))
      have hxi : ∀ (x : (FK (K + 1)).M) (i : ι), K + 1 ≤ wt i → x.1 i = 0 := fun x i hi ↦ by
        have := congrFun x.2 i; change (if wt i < K + 1 then x.1 i else 0) = x.1 i at this
        rw [ite_eq_right (Nat.not_lt.mpr hi)] at this; exact this.symm
      exact kProj_of_rightSplitSES (K := FK K) (L := FK (K + 1)) (Q := piDGMod Q)
        { toFun := { toFun := fun x ↦ ⟨x.1, funext fun i ↦ by
                       have h := congrFun x.2 i; change (if wt i < K then x.1 i else 0) = x.1 i at h
                       change (if wt i < K + 1 then x.1 i else 0) = x.1 i
                       split_ifs with hlt <;> [rfl; (rw [ite_eq_right (by omega)] at h; exact h)]⟩
                     map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
        { toFun := { toFun := fun x c ↦ x.1 c.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
          map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h c ↦ h c.1
          map_d := LinearMap.ext fun x ↦ funext fun c ↦ by
            change (teCell _ _ _ _ _ c.1).d (x.1 c.1) + ∑ i, teDelta _ _ _ _ _ _ c.1 i (F.K.δ c.1 i) (x.1 i) = _
            rw [Finset.sum_eq_zero (fun i _ ↦ by
              by_cases hδ : F.K.δ c.1 i = 0
              · rw [hδ, teDelta, map_zero, LinearMap.zero_comp, LinearMap.zero_apply]
              · rw [hxi x i (by have := hwt c.1 i hδ; omega), map_zero]), add_zero]; rfl }
        { toFun := fun x ↦ ⟨tr K x.1, funext fun i ↦ by
            change (if wt i < K then (if wt i < K then x.1 i else 0) else 0) = (if wt i < K then x.1 i else 0)
            split_ifs <;> rfl⟩
          map_add' := fun _ _ ↦ Subtype.ext (map_add (tr K) _ _)
          map_smul' := fun a x ↦ Subtype.ext (funext fun i ↦ by
            change (if wt i < K then op a.unop • x.1 i else 0) = op a.unop • (if wt i < K then x.1 i else 0)
            split_ifs <;> simp [smul_zero]) }
        { toFun := fun q ↦ ⟨fun i ↦ if hi : wt i = K then (show (teCell he_m he_d F ρ M i).M from q ⟨i, hi⟩) else 0,
            funext fun i ↦ by
              change (if wt i < K + 1 then (if hi : wt i = K then (show (teCell he_m he_d F ρ M i).M from q ⟨i, hi⟩) else 0) else 0) =
                if hi : wt i = K then (show (teCell he_m he_d F ρ M i).M from q ⟨i, hi⟩) else 0
              by_cases h : wt i = K <;> [simp [h]; simp [h]]⟩
          map_add' := fun q₁ q₂ ↦ Subtype.ext (funext fun i ↦ by
            change (if hi : wt i = K then (show (teCell he_m he_d F ρ M i).M from q₁ ⟨i, hi⟩ + q₂ ⟨i, hi⟩) else 0) =
              (if hi : wt i = K then _ else 0) + (if hi : wt i = K then _ else 0)
            split_ifs <;> [rfl; exact (add_zero _).symm])
          map_smul' := fun a q ↦ Subtype.ext (funext fun i ↦ by
            change (if hi : wt i = K then op a.unop • (show (teCell he_m he_d F ρ M i).M from q ⟨i, hi⟩) else 0) =
              op a.unop • (if hi : wt i = K then _ else 0)
            split_ifs <;> [rfl; exact (smul_zero _).symm]) }
        (fun n x hx i ↦ by change (if wt i < K then x.1 i else 0) ∈ _; split_ifs <;> [exact hx i; exact Submodule.zero_mem _])
        (fun n q hq i ↦ by
          change (if hi : wt i = K then (show (teCell he_m he_d F ρ M i).M from q ⟨i, hi⟩) else 0) ∈
            (teCell he_m he_d F ρ M i).grading n
          split_ifs with hi <;> [exact hq ⟨i, hi⟩; exact Submodule.zero_mem _])
        (fun x ↦ Subtype.ext x.2)
        (fun q ↦ funext fun c ↦ by dsimp only; exact dite_eq_left c.2)
        (fun x ↦ Subtype.ext (funext fun i ↦ by
          change (if wt i < K then x.1 i else 0) + (if hi : wt i = K then x.1 i else 0) = x.1 i
          by_cases h1 : wt i < K
          · rw [ite_eq_left h1, dite_eq_right (by omega), add_zero]
          · by_cases h2 : wt i = K
            · rw [ite_eq_right h1, dite_eq_left h2, zero_add]
            · rw [ite_eq_right h1, dite_eq_right h2, add_zero, hxi x i (by omega)]))
        ih (kProj_piDGMod Q hQ)
  let N := 1 + Finset.univ.sup wt
  exact kProj_of_iso (dgModIsoOfEquiv (M := FK N) (N := TE)
    { toFun := { toFun := fun x ↦ x.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      map_smul := fun _ _ ↦ rfl, map_grading := fun _ _ h ↦ h, map_d := rfl }
    { toFun := fun x ↦ ⟨x, funext fun i ↦ ite_eq_left (by have := Finset.le_sup (f := wt) (Finset.mem_univ i); omega)⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (fun _ ↦ rfl) (fun _ ↦ rfl)) (hFK N)

/-- Universal linear evaluation `twistExtMod → N` induced by a family `θ : ∀ i, M.M →ₗ[R] N.M`. -/
def teSingle (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (he_i : ∀ v, e₀ v * e₀ v = e₀ v) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (i : ι)
    (m : (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M)
    (y : ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
      (by rw [← ρ.map_d, he_d, map_zero])).shift (-F.K.deg i)).M) :
    (twistExtMod he_m he_d he_i F ρ M).M :=
  Pi.single (M := fun j ↦ (teCell he_m he_d F ρ M j).M) i (m ⊗ₜ[R] y)

def teEvalCell (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A) (M : DifferentialGradedModule.{0, 0, 0} A₀)
    {N : DifferentialGradedModule.{0, 0, 0} A} (θ : ι → M.M →ₗ[R] N.M) (i : ι) :
    (teCell he_m he_d F ρ M i).M →ₗ[R] N.M :=
  TensorProduct.lift (LinearMap.mk₂ R (fun (m : (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M)
      (y : ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
        (by rw [← ρ.map_d, he_d, map_zero])).shift (-F.K.deg i)).M) ↦ op y.1 • θ i m.1)
    (fun m₁ m₂ y ↦ by change op y.1 • θ i (m₁.1 + m₂.1) = _; rw [map_add, smul_add])
    (fun c m y ↦ by change op y.1 • θ i (c • m.1) = c • _; rw [map_smul, smul_comm _ c])
    (fun _ _ _ ↦ by change op (_ + _) • _ = _; rw [MulOpposite.op_add, add_smul])
    (fun c _ _ ↦ by change op (c • _) • _ = c • _; rw [op_smul, smul_assoc]))

def teEval (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (he_i : ∀ v, e₀ v * e₀ v = e₀ v) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (θ : ι → M.M →ₗ[R] N.M) : (twistExtMod he_m he_d he_i F ρ M).M →ₗ[R] N.M :=
  { toFun := fun x ↦ ∑ i, teEvalCell he_m he_d F ρ M θ i (x i)
    map_add' := fun x y ↦ by
      simp only [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ map_add (teEvalCell he_m he_d F ρ M θ i) (x i) (y i)
    map_smul' := fun r x ↦ by
      simp only [RingHom.id_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ map_smul (teEvalCell he_m he_d F ρ M θ i) r (x i) }

lemma teEval_single (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (θ : ι → M.M →ₗ[R] N.M) (i : ι) (m y) :
    teEval he_m he_d he_i F ρ M θ (teSingle he_m he_d he_i F ρ M i m y) = op y.1 • θ i m.1 := by
  change ∑ j, teEvalCell he_m he_d F ρ M θ j (Pi.single (M := fun k ↦ (teCell he_m he_d F ρ M k).M) i (m ⊗ₜ[R] y) j) = op y.1 • θ i m.1
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]; rfl
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

lemma te_induction (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀)
    {P : (twistExtMod he_m he_d he_i F ρ M).M → Prop}
    (x : (twistExtMod he_m he_d he_i F ρ M).M)
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hsingle : ∀ i m y, P (teSingle he_m he_d he_i F ρ M i m y)) : P x := by
  have hx : x = ∑ i, Pi.single (M := fun j ↦ (teCell he_m he_d F ρ M j).M) i (x i) :=
    funext fun j ↦ by simp [Finset.sum_apply]
  rw [hx]
  refine Finset.sum_induction _ P hadd h0 fun i _ ↦ ?_
  induction x i using TensorProduct.induction_on with
  | zero => simpa using h0
  | add _ _ h1 h2 => rw [Pi.single_add]; exact hadd _ _ h1 h2
  | tmul m y => exact hsingle i m y

lemma teEval_smul (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (θ : ι → M.M →ₗ[R] N.M) (x) (a : A.A) :
    teEval he_m he_d he_i F ρ M θ (op a • x) = op a • teEval he_m he_d he_i F ρ M θ x := by
  induction x using te_induction he_m he_d he_i F ρ M with
  | h0 => simp [smul_zero]
  | hadd _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
  | hsingle i m y =>
  have hs : op a • teSingle he_m he_d he_i F ρ M i m y =
      teSingle he_m he_d he_i F ρ M i m (op a • y) := funext fun j ↦ by
    change op a • Pi.single (M := fun k ↦ (teCell he_m he_d F ρ M k).M) i (m ⊗ₜ[R] y) j =
      Pi.single (M := fun k ↦ (teCell he_m he_d F ρ M k).M) i (m ⊗ₜ[R] (op a • y)) j
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]; exact extG_op_smul_tmul _ _ a m y
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, smul_zero]
  rw [hs, teEval_single, teEval_single, ← mul_smul, ← op_mul]; rfl

lemma teEval_teDelta0 (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (θ : ι → M.M →ₗ[R] N.M) (hL : ∀ i m, θ i (op (e₀ (F.vL i)) • m) = θ i m)
    (hR : ∀ i m, op (ρ.toAlgebraHom (e₀ (F.vR i))) • θ i m = θ i m)
    (j i : ι) (u : (Env.E A₀).A) (m y) :
    teEval he_m he_d he_i F ρ M θ (Pi.single j (teDelta0 he_m he_d he_i F ρ M j i u (m ⊗ₜ[R] y))) =
      op y.1 • sandMap ρ (F.K.deg j) (θ j) u m.1 := by
  induction u using Env.induction_pt A₀ with
  | h0 => simp [smul_zero]
  | hadd _ _ h1 h2 =>
    simp only [map_add, LinearMap.add_apply, Pi.single_add, smul_add, h1, h2]
  | hpt _ _ r s _ _ =>
    rw [teDelta0_pt, sandMap_pt]
    change teEval _ _ _ _ _ _ θ (teSingle _ _ _ _ _ _ j _ _) = _
    rw [teEval_single]
    change op (ρ.toAlgebraHom (e₀ (F.vR j) * s) * y.1) •
      θ j (op (Env.tw A₀ (F.K.deg j) r * e₀ (F.vL j)) • m.1) = _
    rw [op_mul, mul_smul, map_mul, op_mul, mul_smul, hR, op_mul, mul_smul, hL]

lemma teHomOfFamily_aux (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (θ : ι → M.M →ₗ[R] N.M) (k : ℤ)
    (hmem : ∀ i p m, m ∈ M.grading p → θ i m ∈ N.grading (p + F.K.deg i + k))
    (hL : ∀ i m, θ i (op (e₀ (F.vL i)) • m) = θ i m)
    (hR : ∀ i m, op (ρ.toAlgebraHom (e₀ (F.vR i))) • θ i m = θ i m) :
    (∀ n x, x ∈ (twistExtMod he_m he_d he_i F ρ M).grading n →
      teEval he_m he_d he_i F ρ M θ x ∈ N.grading (n + k)) ∧
    (∀ i (p q : ℤ) (m) (hm : m.1 ∈ M.grading p) (y) (hy : y.1 ∈ A.grading (q + -F.K.deg i)),
      teEval he_m he_d he_i F ρ M θ ((twistExtMod he_m he_d he_i F ρ M).d
        (teSingle he_m he_d he_i F ρ M i m y)) =
        op y.1 • θ i (M.d m.1) + ((p + F.K.deg i).negOnePow : ℤ) • (op (A.d y.1) • θ i m.1) +
        (p.negOnePow : ℤ) • (op y.1 • ∑ j, sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i) m.1)) := by
  constructor
  · intro n x hx
    simp only [teEval, LinearMap.coe_mk, AddHom.coe_mk]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    refine Submodule.span_induction (p := fun z _ ↦ teEvalCell he_m he_d F ρ M θ i z ∈ N.grading (n + k)) ?_
      (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
      (fun c _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h) (hx i)
    rintro _ ⟨p, q, mv, yv, hmv, hyv, hpq, rfl⟩
    exact N.mem_grading_congr (by omega)
      (N.smul_mem _ _ _ _ (hmem i p mv.1 hmv) hyv)
  · intro i p q m hm y hy
    have hd : (twistExtMod he_m he_d he_i F ρ M).d (teSingle he_m he_d he_i F ρ M i m y) =
        Pi.single i ((teCell he_m he_d F ρ M i).d (m ⊗ₜ[R] y)) +
        ∑ j, Pi.single j (teDelta he_m he_d he_i F ρ M j i (F.K.δ j i) (m ⊗ₜ[R] y)) := by
      funext j
      change (teCell he_m he_d F ρ M j).d (Pi.single (M := fun k ↦ (teCell he_m he_d F ρ M k).M) i (m ⊗ₜ[R] y) j) +
          ∑ l, teDelta he_m he_d he_i F ρ M j l (F.K.δ j l)
            (Pi.single (M := fun k ↦ (teCell he_m he_d F ρ M k).M) i (m ⊗ₜ[R] y) l) =
        Pi.single (M := fun k ↦ (teCell he_m he_d F ρ M k).M) i ((teCell he_m he_d F ρ M i).d (m ⊗ₜ[R] y)) j +
          (∑ l, Pi.single (M := fun k ↦ (teCell he_m he_d F ρ M k).M) l
            (teDelta he_m he_d he_i F ρ M l i (F.K.δ l i) (m ⊗ₜ[R] y))) j
      rw [Finset.sum_apply,
        Finset.sum_eq_single i (fun l _ hli ↦ by rw [Pi.single_eq_of_ne hli, map_zero]) (by simp),
        Pi.single_eq_same, Finset.sum_eq_single j (fun l _ hlj ↦ Pi.single_eq_of_ne' hlj _) (by simp),
        Pi.single_eq_same]
      congr 1; by_cases h : j = i
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, map_zero]
    rw [hd, map_add, map_sum, Finset.smul_sum]
    have h1 : teEval he_m he_d he_i F ρ M θ (Pi.single i ((teCell he_m he_d F ρ M i).d (m ⊗ₜ[R] y))) =
        op y.1 • θ i (M.d m.1) + ((p + F.K.deg i).negOnePow : ℤ) • (op (A.d y.1) • θ i m.1) := by
      have hdc : (teCell he_m he_d F ρ M i).d (m ⊗ₜ[R] y) =
          (idemCorner M _ _ _).d m ⊗ₜ[R] y +
          (p.negOnePow : ℤ) • (m ⊗ₜ[R] ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i)))
            (ρ.map_grading 0 _ (he_m _)) ((ρ.map_d _).symm.trans (by rw [he_d, map_zero]))).shift (-F.K.deg i)).d y) :=
        extG_d_tmul _ _ hm y
      rw [hdc, Pi.single_add, Pi.single_smul, map_add, map_zsmul]
      change teEval _ _ _ _ _ _ θ (teSingle _ _ _ _ _ _ i _ y) +
        (p.negOnePow : ℤ) • teEval _ _ _ _ _ _ θ (teSingle _ _ _ _ _ _ i m _) = _
      rw [teEval_single, teEval_single]
      congr 1
      change (p.negOnePow : ℤ) • op (((-F.K.deg i).negOnePow : ℤ) • A.d y.1) • θ i m.1 = _
      rw [show op (((-F.K.deg i).negOnePow : ℤ) • A.d y.1) = ((-F.K.deg i).negOnePow : ℤ) • op (A.d y.1) from rfl,
        smul_assoc, smul_smul, fte_negOnePow_neg, ← fte_negOnePow_add]
    rw [h1]
    refine congrArg (op y.1 • θ i (M.d m.1) + ((p + F.K.deg i).negOnePow : ℤ) • (op (A.d y.1) • θ i m.1) + ·) ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change teEval _ _ _ _ _ _ θ (Pi.single j (teDelta0 _ _ _ _ _ _ j i (F.K.δ j i)
      (fdParity (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)) m ⊗ₜ[R] y))) = _
    rw [fdParity_of_mem (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)) hm,
      ← TensorProduct.smul_tmul', map_zsmul, Pi.single_smul, map_zsmul,
      teEval_teDelta0 he_m he_d he_i F ρ M θ hL hR]

/-- Build a strict morphism `twistExtMod ⟶ N` from a Maurer-Cartan-compatible family `θ`. -/
def teHomOfFamily (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (θ : ι → M.M →ₗ[R] N.M)
    (hmem : ∀ i p m, m ∈ M.grading p → θ i m ∈ N.grading (p + F.K.deg i))
    (hL : ∀ i m, θ i (op (e₀ (F.vL i)) • m) = θ i m)
    (hR : ∀ i m, op (ρ.toAlgebraHom (e₀ (F.vR i))) • θ i m = θ i m)
    (hd : ∀ i, dRight M N (θ i) = ∑ j, sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i)) :
    twistExtMod he_m he_d he_i F ρ M ⟶ N :=
  have haux := teHomOfFamily_aux he_m he_d he_i F ρ M θ 0 (by simpa using hmem) hL hR
  { toFun := teEval he_m he_d he_i F ρ M θ
    map_smul := teEval_smul he_m he_d he_i F ρ M θ
    map_grading := fun n x hx ↦ by simpa using haux.1 n x hx
    map_d := LinearMap.ext fun x ↦ by
      induction x using te_induction he_m he_d he_i F ρ M with
      | h0 => simp
      | hadd _ _ h1 h2 => simp only [map_add, LinearMap.comp_apply] at *; rw [h1, h2]
      | hsingle i m y =>
      induction m using DirectSum.Decomposition.inductionOn (idemCorner M _ _ _).grading with
      | zero => simp [teSingle]
      | add m₁ m₂ h1 h2 =>
        have : teSingle he_m he_d he_i F ρ M i (m₁ + m₂) y =
            teSingle he_m he_d he_i F ρ M i m₁ y + teSingle he_m he_d he_i F ρ M i m₂ y := by
          dsimp only [teSingle]; rw [TensorProduct.add_tmul, Pi.single_add]
        simp only [LinearMap.comp_apply, this, map_add] at *; rw [h1, h2]
      | @homogeneous p m =>
      induction y using DirectSum.Decomposition.inductionOn ((idemRightProj A _ _ _).shift (-F.K.deg i)).grading with
      | zero => simp [teSingle]
      | add y₁ y₂ h1 h2 =>
        have : teSingle he_m he_d he_i F ρ M i m.1 (y₁ + y₂) =
            teSingle he_m he_d he_i F ρ M i m.1 y₁ + teSingle he_m he_d he_i F ρ M i m.1 y₂ := by
          dsimp only [teSingle]; rw [TensorProduct.tmul_add, Pi.single_add]
        simp only [LinearMap.comp_apply, this, map_add] at *; rw [h1, h2]
      | @homogeneous q y =>
        change teEval _ _ _ _ _ _ θ ((twistExtMod _ _ _ _ _ _).d (teSingle _ _ _ _ _ _ i m.1 y.1)) =
          N.d (teEval _ _ _ _ _ _ θ (teSingle _ _ _ _ _ _ i m.1 y.1))
        rw [haux.2 i p q m.1 m.2 y.1 y.2, teEval_single,
          N.leibniz (p + F.K.deg i) (q + -F.K.deg i) _ y.1.1 (hmem i p m.1.1 m.2) y.2,
          dRight_eq_iff.mp (hd i) p m.1.1 m.2, smul_add, smul_comm (op y.1.1) (p.negOnePow : ℤ),
          show (∑ j, sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i)) m.1.1 =
            ∑ j, sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i) m.1.1 from by simp]
        abel }

/-- Homotopy boundary of `teEval (fun i ↦ (h i).comp (fdParity M))`. -/
lemma teEval_homotopy_eq (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (h : ι → M.M →ₗ[R] N.M)
    (hmem : ∀ i p m, m ∈ M.grading p → h i m ∈ N.grading (p + (F.K.deg i - 1)))
    (hL : ∀ i m, h i (op (e₀ (F.vL i)) • m) = h i m)
    (hR : ∀ i m, op (ρ.toAlgebraHom (e₀ (F.vR i))) • h i m = h i m)
    (x : (twistExtMod he_m he_d he_i F ρ M).M) :
    let H := teEval he_m he_d he_i F ρ M (fun i ↦ (h i).comp (fdParity M))
    N.d (H x) + H ((twistExtMod he_m he_d he_i F ρ M).d x) =
      teEval he_m he_d he_i F ρ M (fun i ↦
        dRight M N (h i) + ∑ j, sandMap ρ (F.K.deg j - 1) (h j) (F.K.δ j i)) x := by
  intro H
  have hpL : ∀ i m, (h i).comp (fdParity M) (op (e₀ (F.vL i)) • m) = (h i).comp (fdParity M) m := by
    intro i m
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp [smul_zero]
    | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
    | @homogeneous p m =>
      have hmem' : op (e₀ (F.vL i)) • m.1 ∈ M.grading p := by
        simpa using M.smul_mem p 0 m.1 (e₀ (F.vL i)) m.2 (he_m (F.vL i))
      simp only [LinearMap.comp_apply, fdParity_of_mem M m.2, fdParity_of_mem M hmem', map_zsmul, hL]
  have hpR : ∀ i m, op (ρ.toAlgebraHom (e₀ (F.vR i))) • (h i).comp (fdParity M) m =
      (h i).comp (fdParity M) m := fun i m ↦ hR i _
  have haux := teHomOfFamily_aux he_m he_d he_i F ρ M (fun i ↦ (h i).comp (fdParity M)) (-1)
    (fun i p m hm ↦ by simpa [add_assoc, sub_eq_add_neg] using hmem i p _ (fdParity_mem M hm)) hpL hpR
  induction x using te_induction he_m he_d he_i F ρ M with
  | h0 => simp [H]
  | hadd _ _ h1 h2 => simp only [map_add]; rw [← h1, ← h2]; abel
  | hsingle i m y =>
  induction m using DirectSum.Decomposition.inductionOn (idemCorner M _ _ _).grading with
  | zero => simp [H, teSingle]
  | add m₁ m₂ h1 h2 =>
    have : teSingle he_m he_d he_i F ρ M i (m₁ + m₂) y =
        teSingle he_m he_d he_i F ρ M i m₁ y + teSingle he_m he_d he_i F ρ M i m₂ y := by
      dsimp only [teSingle]; rw [TensorProduct.add_tmul, Pi.single_add]
    rw [this, map_add, map_add, map_add, map_add, map_add, ← h1, ← h2]; abel
  | @homogeneous p m =>
  induction y using DirectSum.Decomposition.inductionOn ((idemRightProj A _ _ _).shift (-F.K.deg i)).grading with
  | zero => simp [H, teSingle]
  | add y₁ y₂ h1 h2 =>
    have : teSingle he_m he_d he_i F ρ M i m.1 (y₁ + y₂) =
        teSingle he_m he_d he_i F ρ M i m.1 y₁ + teSingle he_m he_d he_i F ρ M i m.1 y₂ := by
      dsimp only [teSingle]; rw [TensorProduct.tmul_add, Pi.single_add]
    rw [this, map_add, map_add, map_add, map_add, map_add, ← h1, ← h2]; abel
  | @homogeneous q y =>
    have hsm : ∀ j (u : (Env.E A₀).A),
        (p.negOnePow : ℤ) • sandMap ρ (F.K.deg j) ((h j).comp (fdParity M)) u m.1.1 =
          sandMap ρ (F.K.deg j - 1) (h j) u m.1.1 := fun j u ↦ by
      induction u using Env.induction_pt A₀ with
      | h0 => simp [smul_zero]
      | hadd _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, smul_add, h1, h2]
      | hpt a _ r s hr _ =>
        rw [sandMap_pt_of_mem ρ _ _ hr, sandMap_pt_of_mem ρ _ _ hr]
        simp only [LinearMap.comp_apply, fdParity_of_mem M (M.smul_mem p a m.1.1 r m.2 hr),
          map_zsmul, smul_comm (op (ρ.toAlgebraHom s)), smul_smul, ← fte_negOnePow_add]
        exact congrArg (· • _) (env_negOnePow_val_eq ⟨p + a, by ring⟩)
    dsimp only [H]
    rw [haux.2 i p q m.1 m.2 y.1 y.2, teEval_single, teEval_single]
    have hm : m.1.1 ∈ M.grading p := m.2
    have hhm : (h i ∘ₗ fdParity M) m.1.1 ∈ N.grading (p + (F.K.deg i - 1)) :=
      hmem i p _ (fdParity_mem M hm)
    rw [N.leibniz (p + (F.K.deg i - 1)) (q + -F.K.deg i) _ y.1.1 hhm y.2]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, Finset.smul_sum]
    rw [show (fdParity M) m.1.1 = (p.negOnePow : ℤ) • m.1.1 from fdParity_of_mem M hm,
      show (fdParity M) (M.d m.1.1) = ((p + 1).negOnePow : ℤ) • M.d m.1.1 from
        fdParity_of_mem M (M.d_mem p m.1.1 hm),
      show dRight M N (h i) m.1.1 = (p.negOnePow : ℤ) • (N.d (h i m.1.1) - h i (M.d m.1.1)) from
        dRight_of_mem M N (h i) hm]
    simp only [map_zsmul, map_neg, smul_add, smul_sub, smul_neg, neg_smul,
      show p + (F.K.deg i - 1) = (p + F.K.deg i) - 1 by ring, fte_negOnePow_sub_one,
      fte_negOnePow_succ, Finset.smul_sum]
    have hsum_eq : (∑ x, (p.negOnePow : ℤ) • op y.1.1 •
        sandMap ρ (F.K.deg x) (h x ∘ₗ fdParity M) (F.K.δ x i) m.1.1) =
        ∑ x, op y.1.1 • sandMap ρ (F.K.deg x - 1) (h x) (F.K.δ x i) m.1.1 :=
      Finset.sum_congr rfl fun x _ ↦ by rw [smul_comm (p.negOnePow : ℤ) (op y.1.1), hsm x]
    rw [hsum_eq, smul_comm (op y.1.1) (p.negOnePow : ℤ)]
    abel

/-- Extract the underlying family of an `R`-linear map out of `twistExtMod`. -/
def teFamilyOfLin (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (he_i : ∀ v, e₀ v * e₀ v = e₀ v) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (Φ : (twistExtMod he_m he_d he_i F ρ M).M →ₗ[R] N.M) (i : ι) : M.M →ₗ[R] N.M :=
  { toFun := fun m ↦ Φ (teSingle he_m he_d he_i F ρ M i
      ⟨op (e₀ (F.vL i)) • m, by change op _ • op _ • m = _; rw [← mul_smul, ← op_mul, he_i]⟩
      ⟨ρ.toAlgebraHom (e₀ (F.vR i)), by change _ * _ = _; rw [← map_mul, he_i]⟩)
    map_add' := fun m₁ m₂ ↦ by
      rw [← map_add]; dsimp only [teSingle]; rw [← Pi.single_add, ← TensorProduct.add_tmul]
      exact congrArg Φ (congrArg (Pi.single i) (congrArg (· ⊗ₜ[R] _) (Subtype.ext (smul_add _ m₁ m₂))))
    map_smul' := fun r m ↦ by
      rw [RingHom.id_apply, ← map_smul]; dsimp only [teSingle]; rw [← Pi.single_smul, TensorProduct.smul_tmul']
      exact congrArg Φ (congrArg (Pi.single i) (congrArg (· ⊗ₜ[R] _) (Subtype.ext (smul_comm _ r m)))) }

lemma teEval_teFamilyOfLin (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (Φ : (twistExtMod he_m he_d he_i F ρ M).M →ₗ[R] N.M)
    (hsmul : ∀ x (a : A.A), Φ (op a • x) = op a • Φ x) (x) :
    teEval he_m he_d he_i F ρ M (teFamilyOfLin he_m he_d he_i F ρ M Φ) x = Φ x := by
  induction x using te_induction he_m he_d he_i F ρ M with
  | h0 => simp
  | hadd _ _ h1 h2 => simp only [map_add, h1, h2]
  | hsingle i m y =>
  rw [teEval_single]; change op y.1 • Φ (teSingle _ _ _ _ _ _ i _ _) = _
  rw [← hsmul]; congr 1
  funext j
  change op y.1 • Pi.single (M := fun k ↦ (teCell he_m he_d F ρ M k).M) i _ j =
    Pi.single (M := fun k ↦ (teCell he_m he_d F ρ M k).M) i (m ⊗ₜ[R] y) j
  by_cases h : j = i
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
    have h1 := extG_op_smul_tmul (idemCorner M (e₀ (F.vL j)) (he_m _) (he_d _))
      ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR j))) (ρ.map_grading 0 _ (he_m _))
        (by rw [← ρ.map_d, he_d, map_zero])).shift (-F.K.deg j)) y.1
      ⟨op (e₀ (F.vL j)) • m.1, by change op _ • op _ • m.1 = _; rw [← mul_smul, ← op_mul, he_i]⟩
      ⟨ρ.toAlgebraHom (e₀ (F.vR j)), by change _ * _ = _; rw [← map_mul, he_i]⟩
    exact h1.trans (congrArg₂ (· ⊗ₜ[R] ·) (Subtype.ext m.2) (Subtype.ext y.2))
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, smul_zero]

lemma teFamilyOfLin_props (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (Φ : (twistExtMod he_m he_d he_i F ρ M).M →ₗ[R] N.M) (k : ℤ)
    (hmem : ∀ n x, x ∈ (twistExtMod he_m he_d he_i F ρ M).grading n → Φ x ∈ N.grading (n + k))
    (hsmul : ∀ x (a : A.A), Φ (op a • x) = op a • Φ x) :
    let θ := teFamilyOfLin he_m he_d he_i F ρ M Φ
    (∀ i p m, m ∈ M.grading p → θ i m ∈ N.grading (p + F.K.deg i + k)) ∧
    (∀ i m, θ i (op (e₀ (F.vL i)) • m) = θ i m) ∧
    (∀ i m, op (ρ.toAlgebraHom (e₀ (F.vR i))) • θ i m = θ i m) := by
  intro θ; refine ⟨fun i p m hm ↦ hmem (p + F.K.deg i) _ fun j ↦ ?_, fun i m ↦ ?_, fun i m ↦ ?_⟩
  · change Pi.single (M := fun l ↦ (teCell he_m he_d F ρ M l).M) i _ j ∈ _
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same]
      refine Submodule.subset_span ⟨p, F.K.deg j, _, _, by
          change op (e₀ (F.vL j)) • m ∈ M.grading p; simpa using M.smul_mem p 0 m _ hm (he_m _),
        by change ρ.toAlgebraHom (e₀ (F.vR j)) ∈ A.grading (F.K.deg j + -F.K.deg j)
           rw [add_neg_cancel]; exact ρ.map_grading 0 _ (he_m _), rfl, rfl⟩
    · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _
  · dsimp only [θ, teFamilyOfLin, LinearMap.coe_mk, AddHom.coe_mk, teSingle]
    exact congrArg Φ (congrArg (Pi.single i) (congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
      change op _ • op _ • m = _; rw [← mul_smul, ← op_mul, he_i]))))
  · dsimp only [θ, teFamilyOfLin, LinearMap.coe_mk, AddHom.coe_mk, teSingle]
    rw [← hsmul]; congr 1; funext j
    change op (ρ.toAlgebraHom (e₀ (F.vR i))) •
      Pi.single (M := fun l ↦ (teCell he_m he_d F ρ M l).M) i _ j = _
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same]
      exact (extG_op_smul_tmul _ _ _ _ _).trans (congrArg (_ ⊗ₜ[R] ·) (Subtype.ext (by
        change ρ.toAlgebraHom (e₀ (F.vR j)) * ρ.toAlgebraHom (e₀ (F.vR j)) = _
        rw [← map_mul, he_i])))
    · rw [Pi.single_eq_of_ne h, smul_zero]

lemma teFamilyOfHom_d (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    (Φ : twistExtMod he_m he_d he_i F ρ M ⟶ N) (i : ι) :
    dRight M N (teFamilyOfLin he_m he_d he_i F ρ M Φ.toFun i) =
      ∑ j, sandMap ρ (F.K.deg j) (teFamilyOfLin he_m he_d he_i F ρ M Φ.toFun j) (F.K.δ j i) := by
  let θ := teFamilyOfLin he_m he_d he_i F ρ M Φ.toFun
  have hp := teFamilyOfLin_props he_m he_d he_i F ρ M Φ.toFun 0 (by simpa using Φ.map_grading) Φ.map_smul
  have haux := teHomOfFamily_aux he_m he_d he_i F ρ M θ 0 hp.1 hp.2.1 hp.2.2
  rw [dRight_eq_iff]; intro p m hm
  let mv : (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M :=
    ⟨op (e₀ (F.vL i)) • m, by change op _ • op _ • m = _; rw [← mul_smul, ← op_mul, he_i]⟩
  let yv : ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
      (by rw [← ρ.map_d, he_d]; exact map_zero _)).shift (-F.K.deg i)).M :=
    ⟨ρ.toAlgebraHom (e₀ (F.vR i)), by change _ * _ = _; rw [← map_mul, he_i]⟩
  have h1 := haux.2 i p (F.K.deg i) mv (by simpa using M.smul_mem p 0 m _ hm (he_m _)) yv
    (by change ρ.toAlgebraHom (e₀ (F.vR i)) ∈ A.grading (F.K.deg i + -F.K.deg i)
        rw [add_neg_cancel]; exact ρ.map_grading 0 _ (he_m _))
  rw [teEval_teFamilyOfLin _ _ _ _ _ _ Φ.toFun Φ.map_smul] at h1
  have hΦd : Φ.toFun ((twistExtMod he_m he_d he_i F ρ M).d (teSingle he_m he_d he_i F ρ M i mv yv)) =
      N.d (Φ.toFun (teSingle he_m he_d he_i F ρ M i mv yv)) := LinearMap.congr_fun Φ.map_d _
  have hde : A.d yv.1 = 0 := (ρ.map_d _).symm.trans (by rw [he_d, map_zero])
  have hdm : M.d mv.1 = op (e₀ (F.vL i)) • M.d m := by
    change M.d (op (e₀ (F.vL i)) • m) = _
    rw [M.leibniz p 0 m _ hm (he_m _), he_d, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
  rw [hΦd, hde, MulOpposite.op_zero, zero_smul, smul_zero, add_zero, hdm, hp.2.1, hp.2.2] at h1
  have hsum : ∀ j, op yv.1 • sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i) mv.1 =
      sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i) m := fun j ↦ by
    have hmul : sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i * F.K.f i) =
        sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i) := by rw [F.K.δ_right]
    rw [sandMap_mul ρ (F.K.deg j) (θ j) (F.K.δ_mem j i), F.f_eq i] at hmul
    have := LinearMap.congr_fun hmul m
    rw [sandMap_pt_of_mem ρ _ _ (he_m _), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at this
    exact this
  rw [Finset.smul_sum, Finset.sum_congr rfl fun j _ ↦ hsum j] at h1
  rw [LinearMap.sum_apply]; exact h1

lemma teAlpha_dRight (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_i : ∀ v, e₀ v * e₀ v = e₀ v)
    (g : ι → A.A) (hg_m : ∀ i, g i ∈ A.grading (F.K.deg i))
    (hg_l : ∀ i, ρ.toAlgebraHom (e₀ (F.vL i)) * g i = g i)
    (hg_r : ∀ i, g i * ρ.toAlgebraHom (e₀ (F.vR i)) = g i)
    (hg_d : ∀ i, A.d (g i) = ρ.toAlgebraHom (F.ω i) +
      ∑ j, envActAlong A₀ ρ.toAlgebraHom (F.K.deg j) (g j) (F.K.δ j i))
    {M N : DifferentialGradedModule.{0, 0, 0} A}
    (u : restrictScalars ρ M ⟶ restrictScalars ρ N) :
    let uR : M.M →ₗ[R] N.M := u.toFun
    let θ : ι → (restrictScalars ρ M).M →ₗ[R] N.M := fun i ↦
      { toFun := fun (m : M.M) ↦ uR (op (g i) • m) - op (g i) • uR m
        map_add' := fun (x y : M.M) ↦ by
          change uR (op (g i) • (x + y)) - op (g i) • uR (x + y) =
            (uR (op (g i) • x) - op (g i) • uR x) + (uR (op (g i) • y) - op (g i) • uR y)
          simp only [smul_add, map_add]; abel
        map_smul' := fun r (m : M.M) ↦ by
          change uR (op (g i) • r • m) - op (g i) • uR (r • m) =
            r • (uR (op (g i) • m) - op (g i) • uR m)
          rw [smul_comm (op (g i)) r m, uR.map_smul, uR.map_smul, smul_comm (op (g i)) r (uR m), smul_sub] }
    (∀ i p m, m ∈ (restrictScalars ρ M).grading p → θ i m ∈ N.grading (p + F.K.deg i)) ∧
    (∀ i m, θ i (op (e₀ (F.vL i)) • m) = θ i m) ∧
    (∀ i m, op (ρ.toAlgebraHom (e₀ (F.vR i))) • θ i m = θ i m) ∧
    (∀ i, dRight (restrictScalars ρ M) N (θ i) =
      ∑ j, sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i)) := by
  intro uR θ
  have hud : ∀ m : M.M, uR (M.d m) = N.d (uR m) := fun m ↦ LinearMap.congr_fun u.map_d m
  have hus : ∀ (m : M.M) (a : A₀.A), uR (op (ρ.toAlgebraHom a) • m) =
      op (ρ.toAlgebraHom a) • uR m := fun m a ↦ u.map_smul m a
  refine ⟨fun i p (m : M.M) hm ↦ sub_mem (u.map_grading _ _ (M.smul_mem p _ m _ hm (hg_m i)))
      (N.smul_mem p _ _ _ (u.map_grading p m hm) (hg_m i)),
    fun i (m : M.M) ↦ by
      change uR (op (g i) • op (ρ.toAlgebraHom (e₀ (F.vL i))) • m) -
          op (g i) • uR (op (ρ.toAlgebraHom (e₀ (F.vL i))) • m) = _
      simp only [hus, ← mul_smul, ← op_mul, hg_l]
      exact rfl,
    fun i (m : M.M) ↦ by
      change op (ρ.toAlgebraHom (e₀ (F.vR i))) • (uR (op (g i) • m) - op (g i) • uR m) = _
      simp only [smul_sub, ← hus, ← mul_smul, ← op_mul, hg_r]
      exact rfl,
    fun i ↦ dRight_eq_iff.mpr fun p (m : M.M) hm ↦ ?_⟩
  rw [LinearMap.sum_apply]
  change N.d (uR (op (g i) • m) - op (g i) • uR m) =
    (uR (op (g i) • M.d m) - op (g i) • uR (M.d m)) +
    (p.negOnePow : ℤ) • ∑ j, sandMap ρ (F.K.deg j) (θ j) (F.K.δ j i) m
  have hum : uR m ∈ N.grading p := u.map_grading p m hm
  rw [map_sub, ← hud, M.leibniz p _ m _ hm (hg_m i), N.leibniz p _ (uR m) _ hum (hg_m i),
    ← hud, map_add, map_zsmul, hg_d i]
  have hterm : ∀ j (v : (Env.E A₀).A),
      uR (op (envActAlong A₀ ρ.toAlgebraHom (F.K.deg j) (g j) v) • m) -
        op (envActAlong A₀ ρ.toAlgebraHom (F.K.deg j) (g j) v) • uR m =
      sandMap ρ (F.K.deg j) (θ j) v m := fun j v ↦ by
    induction v using Env.induction_pt A₀ with
    | h0 => simp [MulOpposite.op_zero]
    | hadd _ _ h1 h2 =>
      simp only [map_add, LinearMap.add_apply, MulOpposite.op_add, add_smul, ← h1, ← h2]; abel
    | hpt a _ r s hr _ =>
      letI : Module A₀.Aᵐᵒᵖ M.M := (restrictScalars ρ M).rmodule
      have hres : (op r • m) = op (ρ.toAlgebraHom r) • m := rfl
      rw [envActAlong_pt_of_mem A₀ ρ.toAlgebraHom _ _ hr, sandMap_pt_of_mem ρ _ _ hr]
      dsimp only [θ, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [show ∀ (c : ℤ) (x : A.A), op (c • x) = c • op x from fun _ _ ↦ rfl, smul_assoc,
        map_zsmul, op_mul, mul_smul, hres, hus, smul_sub]
  have hsum : ∀ (t : Finset ι) (f : ι → A.A),
      op (∑ j ∈ t, f j) • m = ∑ j ∈ t, op (f j) • m := fun t f ↦ by
    change MulOpposite.opAddEquiv (∑ j ∈ t, f j) • m = _
    rw [map_sum, Finset.sum_smul]; rfl
  have hsum' : ∀ (t : Finset ι) (f : ι → A.A),
      op (∑ j ∈ t, f j) • uR m = ∑ j ∈ t, op (f j) • uR m := fun t f ↦ by
    change MulOpposite.opAddEquiv (∑ j ∈ t, f j) • uR m = _
    rw [map_sum, Finset.sum_smul]; rfl
  simp only [MulOpposite.op_add, add_smul, map_add, hus, hsum, hsum', map_sum]
  rw [Finset.sum_congr rfl fun j _ ↦ (hterm j _).symm, Finset.sum_sub_distrib, smul_add, smul_add,
    smul_sub]
  abel

lemma acyclic_twistExtMod (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (wt : ι → ℕ)
    (hwt : ∀ j i, F.K.δ j i ≠ 0 → wt j < wt i) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀)
    (hcell : ∀ i n x, x ∈ (teCell he_m he_d F ρ M i).grading (n + 1) →
      (teCell he_m he_d F ρ M i).d x = 0 → ∃ y ∈ (teCell he_m he_d F ρ M i).grading n,
        (teCell he_m he_d F ρ M i).d y = x) :
    ∀ n x, x ∈ (twistExtMod he_m he_d he_i F ρ M).grading (n + 1) →
      (twistExtMod he_m he_d he_i F ρ M).d x = 0 →
      ∃ y ∈ (twistExtMod he_m he_d he_i F ρ M).grading n,
        (twistExtMod he_m he_d he_i F ρ M).d y = x := by
  let TE := twistExtMod he_m he_d he_i F ρ M
  have haux : ∀ K n (x : TE.M), x ∈ TE.grading (n + 1) → TE.d x = 0 →
      (∀ i, K ≤ wt i → x i = 0) → ∃ y ∈ TE.grading n, TE.d y = x ∧ ∀ i, K ≤ wt i → y i = 0 := by
    intro K; induction K with
    | zero =>
      intro n x _ _ hx0
      exact ⟨0, Submodule.zero_mem _, by rw [map_zero]; exact (funext fun i ↦ hx0 i (Nat.zero_le _)).symm,
        fun _ _ ↦ rfl⟩
    | succ K ih =>
      intro n x hxm hxd hx0
      have htop : ∀ i, wt i = K → ∃ y ∈ (teCell he_m he_d F ρ M i).grading n,
          (teCell he_m he_d F ρ M i).d y = x i := fun i hi ↦ by
        refine hcell i n (x i) (hxm i) ?_
        have h1 := congrFun hxd i
        change (teCell _ _ _ _ _ i).d (x i) + ∑ l, teDelta _ _ _ _ _ _ i l (F.K.δ i l) (x l) = 0 at h1
        rw [Finset.sum_eq_zero (fun l _ ↦ by
          by_cases hδ : F.K.δ i l = 0
          · rw [hδ, teDelta, map_zero, LinearMap.zero_comp, LinearMap.zero_apply]
          · rw [hx0 l (by have := hwt i l hδ; omega), map_zero]), add_zero] at h1
        exact h1
      let y₁ : TE.M := fun i ↦ if hi : wt i = K then (htop i hi).choose else 0
      have hy₁m : y₁ ∈ TE.grading n := fun i ↦ by
        dsimp only [y₁]; split_ifs with hi <;> [exact (htop i hi).choose_spec.1; exact Submodule.zero_mem _]
      have hx'0 : ∀ i, K ≤ wt i → (x - TE.d y₁) i = 0 := fun i hi ↦ by
        change x i - ((teCell _ _ _ _ _ i).d (y₁ i) + ∑ l, teDelta _ _ _ _ _ _ i l (F.K.δ i l) (y₁ l)) = 0
        rw [Finset.sum_eq_zero (fun l _ ↦ by
          by_cases hδ : F.K.δ i l = 0
          · rw [hδ, teDelta, map_zero, LinearMap.zero_comp, LinearMap.zero_apply]
          · have hyl : y₁ l = 0 := dite_eq_right (by have := hwt i l hδ; omega)
            rw [hyl, map_zero]), add_zero]
        by_cases h : wt i = K
        · have hyi : y₁ i = (htop i h).choose := dite_eq_left h
          rw [hyi, (htop i h).choose_spec.2, sub_self]
        · have hyi : y₁ i = 0 := dite_eq_right h
          rw [hyi, map_zero, sub_zero, hx0 i (by omega)]
      obtain ⟨y₂, hy₂m, hy₂d, hy₂0⟩ := ih n (x - TE.d y₁) (sub_mem hxm (TE.d_mem n y₁ hy₁m))
        (by rw [map_sub, hxd, show TE.d (TE.d y₁) = 0 from LinearMap.congr_fun TE.d_comp_d y₁, sub_self]) hx'0
      refine ⟨y₁ + y₂, add_mem hy₁m hy₂m, by rw [map_add, hy₂d, add_sub_cancel], fun i hi ↦ by
        change y₁ i + y₂ i = 0
        rw [show y₁ i = 0 from dite_eq_right (by omega), hy₂0 i (by omega), add_zero]⟩
  intro n x hxm hxd
  obtain ⟨y, hym, hyd, _⟩ := haux (1 + Finset.univ.sup wt) n x hxm hxd (fun i hi ↦
    absurd hi (by have := Finset.le_sup (f := wt) (Finset.mem_univ i); omega))
  exact ⟨y, hym, hyd⟩

lemma teFamilyOfHomotopy (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) {N : DifferentialGradedModule.{0, 0, 0} A}
    {Φ₁ Φ₂ : twistExtMod he_m he_d he_i F ρ M ⟶ N} (H : Homotopy Φ₁ Φ₂) :
    let h := fun i ↦ (teFamilyOfLin he_m he_d he_i F ρ M
      { toFun := fun x ↦ H.toLinearMap x, map_add' := H.toLinearMap.map_add
        map_smul' := fun r x ↦ by
          have := H.toLinearMap.map_smul (op (algebraMap R A.A r)) x
          simpa [op_algebraMap_smul] using this } i).comp (fdParity M)
    (∀ i p m, m ∈ M.grading p → h i m ∈ N.grading (p + (F.K.deg i - 1))) ∧
    (∀ i m, h i (op (e₀ (F.vL i)) • m) = h i m) ∧
    (∀ i m, op (ρ.toAlgebraHom (e₀ (F.vR i))) • h i m = h i m) ∧
    (∀ i, teFamilyOfLin he_m he_d he_i F ρ M Φ₁.toFun i -
        teFamilyOfLin he_m he_d he_i F ρ M Φ₂.toFun i =
      dRight M N (h i) + ∑ j, sandMap ρ (F.K.deg j - 1) (h j) (F.K.δ j i)) := by
  let HR : (twistExtMod he_m he_d he_i F ρ M).M →ₗ[R] N.M :=
    { toFun := fun x ↦ H.toLinearMap x, map_add' := H.toLinearMap.map_add
      map_smul' := fun r x ↦ by
        have := H.toLinearMap.map_smul (op (algebraMap R A.A r)) x
        simpa [op_algebraMap_smul] using this }
  have hp := teFamilyOfLin_props he_m he_d he_i F ρ M HR (-1)
    (fun n x hx ↦ by
      change H.toLinearMap x ∈ N.grading (n + -1); rw [← sub_eq_add_neg]; exact H.map_grading n x hx)
    (fun x a ↦ H.toLinearMap.map_smul (op a) x)
  intro h
  have hmem : ∀ i p m, m ∈ M.grading p → h i m ∈ N.grading (p + (F.K.deg i - 1)) :=
    fun i p m hm ↦ N.mem_grading_congr (by omega) (hp.1 i p _ (fdParity_mem M hm))
  have hL : ∀ i m, h i (op (e₀ (F.vL i)) • m) = h i m := fun i m ↦ by
    induction m using DirectSum.Decomposition.inductionOn M.grading with
    | zero => simp [smul_zero]
    | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
    | @homogeneous p m =>
      have hm' : op (e₀ (F.vL i)) • m.1 ∈ M.grading p := by
        simpa using M.smul_mem p 0 m.1 (e₀ (F.vL i)) m.2 (he_m (F.vL i))
      change teFamilyOfLin he_m he_d he_i F ρ M HR i (fdParity M (op (e₀ (F.vL i)) • m.1)) =
        teFamilyOfLin he_m he_d he_i F ρ M HR i (fdParity M m.1)
      rw [fdParity_of_mem M m.2, fdParity_of_mem M hm', map_zsmul, map_zsmul, hp.2.1]
  have hR : ∀ i m, op (ρ.toAlgebraHom (e₀ (F.vR i))) • h i m = h i m := fun i m ↦ hp.2.2 i _
  refine ⟨hmem, hL, hR, fun i ↦ LinearMap.ext fun m ↦ ?_⟩
  have hpar2 : ∀ i, (h i).comp (fdParity M) = teFamilyOfLin he_m he_d he_i F ρ M HR i := fun i ↦
    LinearMap.ext fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn M.grading with
      | zero => simp
      | add _ _ h1 h2 => simp only [map_add, h1, h2]
      | @homogeneous p x =>
        change teFamilyOfLin he_m he_d he_i F ρ M HR i (fdParity M (fdParity M x.1)) = _
        rw [fdParity_of_mem M x.2, map_zsmul, fdParity_of_mem M x.2, smul_smul,
          fte_negOnePow_sq, one_smul]
  let mv : (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M :=
    ⟨op (e₀ (F.vL i)) • m, by change op _ • op _ • m = _; rw [← mul_smul, ← op_mul, he_i]⟩
  let yv : ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
      (by rw [← ρ.map_d, he_d]; exact map_zero _)).shift (-F.K.deg i)).M :=
    ⟨ρ.toAlgebraHom (e₀ (F.vR i)), by change _ * _ = _; rw [← map_mul, he_i]⟩
  have heq := teEval_homotopy_eq he_m he_d he_i F ρ M h hmem hL hR
    (teSingle he_m he_d he_i F ρ M i mv yv)
  simp only [hpar2, teEval_teFamilyOfLin _ _ _ _ _ _ HR (fun x a ↦ H.toLinearMap.map_smul (op a) x),
    teEval_single, LinearMap.add_apply, LinearMap.sum_apply] at heq
  have h1 : Φ₁.toFun (teSingle he_m he_d he_i F ρ M i mv yv) -
      Φ₂.toFun (teSingle he_m he_d he_i F ρ M i mv yv) =
      op yv.1 • (dRight M N (h i) mv.1 + ∑ j, sandMap ρ (F.K.deg j - 1) (h j) (F.K.δ j i) mv.1) :=
    (H.homotopy_eq _).trans heq
  refine h1.trans (by
    rw [smul_add, Finset.smul_sum]
    have hdr : ∀ x, op yv.1 • dRight M N (h i) (op (e₀ (F.vL i)) • x) = dRight M N (h i) x := fun x ↦ by
      induction x using DirectSum.Decomposition.inductionOn M.grading with
      | zero => simp [smul_zero]
      | add x y h1 h2 => simp only [smul_add, map_add, h1, h2]
      | @homogeneous p m =>
        have hm' : op (e₀ (F.vL i)) • m.1 ∈ M.grading p := by
          simpa using M.smul_mem p 0 m.1 _ m.2 (he_m _)
        have hdm : M.d (op (e₀ (F.vL i)) • m.1) = op (e₀ (F.vL i)) • M.d m.1 := by
          rw [M.leibniz p 0 m.1 _ m.2 (he_m _), he_d, MulOpposite.op_zero, zero_smul, smul_zero, add_zero]
        simp only [dRight_of_mem M N (h i) hm', dRight_of_mem M N (h i) m.2, hdm, hL,
          smul_comm (op yv.1) (p.negOnePow : ℤ)]
        exact congrArg ((p.negOnePow : ℤ) • ·) (by
          rw [smul_sub, hR]
          have hde : A.d yv.1 = 0 := (ρ.map_d _).symm.trans (by rw [he_d, map_zero])
          have h2 : N.d (h i m.1) = op yv.1 • N.d (h i m.1) := by
            have := N.leibniz (p + (F.K.deg i - 1)) 0 (h i m.1) yv.1 (hmem i p m.1 m.2)
              (ρ.map_grading 0 _ (he_m _))
            rw [hR, hde, MulOpposite.op_zero, zero_smul, smul_zero, add_zero] at this; exact this
          rw [← h2])
    rw [hdr m, LinearMap.add_apply, LinearMap.sum_apply]
    change dRight M N (h i) m + ∑ j, op yv.1 • sandMap ρ (F.K.deg j - 1) (h j) (F.K.δ j i) mv.1 =
      dRight M N (h i) m + ∑ j, sandMap ρ (F.K.deg j - 1) (h j) (F.K.δ j i) m
    refine congrArg (dRight M N (h i) m + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hmul : sandMap ρ (F.K.deg j - 1) (h j) (F.K.δ j i * F.K.f i) =
        sandMap ρ (F.K.deg j - 1) (h j) (F.K.δ j i) := by rw [F.K.δ_right]
    rw [sandMap_mul ρ (F.K.deg j - 1) (h j) (F.K.δ_mem j i), F.f_eq i] at hmul
    have := LinearMap.congr_fun hmul m
    rw [sandMap_pt_of_mem ρ _ _ (he_m _), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul] at this
    exact this)

/-- Helper: action of `Env.E A₀` on a general `m : M.M` landing in `teCell i`. -/
def teActElem (he_m : ∀ v, e₀ v ∈ A₀.grading 0) (he_d : ∀ v, A₀.d (e₀ v) = 0)
    (he_i : ∀ v, e₀ v * e₀ v = e₀ v) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (i : ι) :
    (Env.E A₀).A →ₗ[R] M.M →ₗ[R] (teCell he_m he_d F ρ M i).M :=
  let mkM (r : A₀.A) (m : M.M) : (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M :=
    ⟨op (Env.tw A₀ (F.K.deg i) r * e₀ (F.vL i)) • m, by
      change op (e₀ (F.vL i)) • op _ • m = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩
  let mkY (s : A₀.A) : ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
      ((ρ.map_d _).symm.trans (by rw [he_d, map_zero]))).shift (-F.K.deg i)).M :=
    ⟨ρ.toAlgebraHom (e₀ (F.vR i) * s), by
      change ρ.toAlgebraHom (e₀ (F.vR i)) * _ = _; rw [← map_mul, ← mul_assoc, he_i]⟩
  let f (r s : A₀.A) : M.M →ₗ[R] (teCell he_m he_d F ρ M i).M :=
    { toFun := fun m ↦ mkM r m ⊗ₜ[R] mkY s
      map_add' := fun m₁ m₂ ↦ by rw [← TensorProduct.add_tmul]; exact congrArg (· ⊗ₜ[R] _) (Subtype.ext (smul_add _ m₁ m₂))
      map_smul' := fun c m ↦ by rw [RingHom.id_apply, TensorProduct.smul_tmul']; exact congrArg (· ⊗ₜ[R] _) (Subtype.ext (smul_comm _ c m)) }
  Env.liftE A₀ (LinearMap.mk₂ R f
    (fun r₁ r₂ s ↦ LinearMap.ext fun m ↦ by
      change mkM (r₁ + r₂) m ⊗ₜ[R] mkY s = mkM r₁ m ⊗ₜ[R] mkY s + mkM r₂ m ⊗ₜ[R] mkY s
      rw [← TensorProduct.add_tmul]
      exact congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
        change op (Env.tw A₀ _ (r₁ + r₂) * _) • m = op _ • m + op _ • m
        rw [map_add, add_mul, MulOpposite.op_add, add_smul])))
    (fun c r s ↦ LinearMap.ext fun m ↦ by
      change mkM (c • r) m ⊗ₜ[R] mkY s = c • (mkM r m ⊗ₜ[R] mkY s)
      rw [TensorProduct.smul_tmul']
      exact congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
        change op (Env.tw A₀ _ (c • r) * _) • m = c • op _ • m
        rw [map_smul, smul_mul_assoc, op_smul, smul_assoc])))
    (fun r s₁ s₂ ↦ LinearMap.ext fun m ↦ by
      change mkM r m ⊗ₜ[R] mkY (s₁ + s₂) = mkM r m ⊗ₜ[R] mkY s₁ + mkM r m ⊗ₜ[R] mkY s₂
      rw [← TensorProduct.tmul_add]
      exact congrArg (_ ⊗ₜ[R] ·) (Subtype.ext (by
        change ρ.toAlgebraHom (_ * (s₁ + s₂)) = _ + _; rw [mul_add, map_add])))
    (fun c r s ↦ LinearMap.ext fun m ↦ by
      change mkM r m ⊗ₜ[R] mkY (c • s) = c • (mkM r m ⊗ₜ[R] mkY s)
      rw [← TensorProduct.tmul_smul]
      exact congrArg (_ ⊗ₜ[R] ·) (Subtype.ext (by
        change ρ.toAlgebraHom (_ * (c • s)) = c • _; rw [mul_smul_comm, map_smul]))))

lemma teActElem_pt (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (i : ι) (r s : A₀.A) (m : M.M) :
    teActElem he_m he_d he_i F ρ M i (Env.pt A₀ r s) m =
      (⟨op (Env.tw A₀ (F.K.deg i) r * e₀ (F.vL i)) • m, by
          change op (e₀ (F.vL i)) • op _ • m = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ :
        (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M) ⊗ₜ[R]
      (⟨ρ.toAlgebraHom (e₀ (F.vR i) * s), by
          change ρ.toAlgebraHom (e₀ (F.vR i)) * _ = _; rw [← map_mul, ← mul_assoc, he_i]⟩ :
        ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
          ((ρ.map_d _).symm.trans (by rw [he_d, map_zero]))).shift (-F.K.deg i)).M) := by
  dsimp only [teActElem]; rw [Env.liftE_pt]; rfl

lemma teActElem_smul_right (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (i : ι) (u : (Env.E A₀).A) (c : A₀.A) (m : M.M) :
    teActElem he_m he_d he_i F ρ M i (u * Env.pt A₀ 1 c) m =
      op (ρ.toAlgebraHom c) • teActElem he_m he_d he_i F ρ M i u m := by
  induction u using Env.induction_pt A₀ with
  | h0 => simp [zero_mul, map_zero, smul_zero]
  | hadd _ _ h1 h2 => simp only [add_mul, map_add, LinearMap.add_apply, smul_add, h1, h2]
  | hpt p q r s hr hs =>
    induction c using DirectSum.Decomposition.inductionOn A₀.grading with
    | zero => simp [Env.pt_zero_right, mul_zero, map_zero, MulOpposite.op_zero]
    | add _ _ h1 h2 => simp only [Env.pt_add_right, mul_add, map_add, LinearMap.add_apply, MulOpposite.op_add, add_smul, h1, h2]
    | @homogeneous d c =>
      rw [Env.pt_mul A₀ hr hs (SetLike.one_mem_graded A₀.grading) c.2]
      simp only [mul_zero, add_zero, Int.negOnePow_zero, one_smul, one_mul, teActElem_pt]
      have h2 := extG_op_smul_tmul (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _))
        ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
          ((ρ.map_d _).symm.trans (by rw [he_d, map_zero]))).shift (-F.K.deg i)) (ρ.toAlgebraHom c.1)
        ⟨op (Env.tw A₀ (F.K.deg i) r * e₀ (F.vL i)) • m, by
          change op _ • op _ • m = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩
        ⟨ρ.toAlgebraHom (e₀ (F.vR i) * s), by
          change ρ.toAlgebraHom _ * _ = _; rw [← map_mul, ← mul_assoc, he_i]⟩
      exact (congrArg (_ ⊗ₜ[R] ·) (Subtype.ext (by
        change ρ.toAlgebraHom (e₀ (F.vR i) * (s * c.1)) = ρ.toAlgebraHom (e₀ (F.vR i) * s) * ρ.toAlgebraHom c.1
        rw [← map_mul, mul_assoc]))).trans h2.symm

lemma teActElem_smul_left (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (i : ι) {p q : ℤ} {c : A₀.A} {u : (Env.E A₀).A}
    (hc : c ∈ A₀.grading p) (hu : u ∈ (Env.E A₀).grading q) (m : M.M) :
    teActElem he_m he_d he_i F ρ M i (u * Env.pt A₀ c 1) m =
      ((p * (q + F.K.deg i)).negOnePow : ℤ) • teActElem he_m he_d he_i F ρ M i u (op c • m) := by
  change u ∈ tensorProductGrading (oppAlgebra A₀) A₀ q at hu
  refine Submodule.span_induction (p := fun z _ ↦ teActElem he_m he_d he_i F ρ M i (z * Env.pt A₀ c 1) m =
      ((p * (q + F.K.deg i)).negOnePow : ℤ) • teActElem he_m he_d he_i F ρ M i z (op c • m))
    ?_ (by simp [zero_mul, map_zero, smul_zero])
    (fun _ _ _ _ h1 h2 ↦ by simp only [add_mul, map_add, LinearMap.add_apply, smul_add, h1, h2])
    (fun r _ _ h ↦ by simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, h, smul_comm r]) hu
  rintro _ ⟨a, b, r', s, hr', hs, hab, rfl⟩
  obtain ⟨r, rfl⟩ := (Env.lo A₀).surjective r'
  have hr : r ∈ A₀.grading a := by
    have := ((opposite R A₀).mem_grading_iff a (Env.lo A₀ r)).mp hr'; rwa [Env.equiv_lo] at this
  change teActElem he_m he_d he_i F ρ M i (Env.pt A₀ r s * Env.pt A₀ c 1) m =
    ((p * (q + F.K.deg i)).negOnePow : ℤ) • teActElem he_m he_d he_i F ρ M i (Env.pt A₀ r s) (op c • m)
  rw [Env.pt_mul A₀ hr hs hc (SetLike.one_mem_graded A₀.grading), mul_one, Units.smul_def,
    map_zsmul, LinearMap.smul_apply, teActElem_pt, teActElem_pt]
  have hL : (⟨op (Env.tw A₀ (F.K.deg i) (c * r) * e₀ (F.vL i)) • m, by
        change op _ • op _ • m = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ :
        (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M) =
      (((p + a) * F.K.deg i).negOnePow : ℤ) • ⟨op (c * r * e₀ (F.vL i)) • m, by
        change op _ • op _ • m = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ := Subtype.ext (by
    change op (Env.tw A₀ _ (c * r) * _) • m = (((p + a) * F.K.deg i).negOnePow : ℤ) • _
    rw [Env.tw_of_mem A₀ _ (SetLike.mul_mem_graded hc hr), smul_mul_assoc,
      show op ((((p + a) * F.K.deg i).negOnePow : ℤ) • (c * r * e₀ (F.vL i))) =
        (((p + a) * F.K.deg i).negOnePow : ℤ) • op (c * r * e₀ (F.vL i)) from rfl, smul_assoc])
  have hR : (⟨op (Env.tw A₀ (F.K.deg i) r * e₀ (F.vL i)) • op c • m, by
        change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ :
        (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M) =
      ((a * F.K.deg i).negOnePow : ℤ) • ⟨op (c * r * e₀ (F.vL i)) • m, by
        change op _ • op _ • m = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ := Subtype.ext (by
    change op (Env.tw A₀ _ r * _) • op c • m = ((a * F.K.deg i).negOnePow : ℤ) • _
    rw [Env.tw_of_mem A₀ _ hr, smul_mul_assoc,
      show op (((a * F.K.deg i).negOnePow : ℤ) • (r * e₀ (F.vL i))) =
        ((a * F.K.deg i).negOnePow : ℤ) • op (r * e₀ (F.vL i)) from rfl,
      smul_assoc, ← mul_smul, ← op_mul]
    exact congrArg (fun x ↦ ((a * F.K.deg i).negOnePow : ℤ) • op x • m) (mul_assoc _ _ _).symm)
  rw [hL, hR]; simp only [← TensorProduct.smul_tmul', smul_smul, ← fte_negOnePow_add]
  exact congrArg (· • _) (env_negOnePow_val_eq ⟨0, by rw [← hab]; ring⟩)

lemma teActElem_mem (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (i : ι) {p q : ℤ} {u : (Env.E A₀).A} {m : M.M}
    (hu : u ∈ (Env.E A₀).grading q) (hm : m ∈ M.grading p) :
    teActElem he_m he_d he_i F ρ M i u m ∈ (teCell he_m he_d F ρ M i).grading (p + q + F.K.deg i) := by
  change u ∈ tensorProductGrading (oppAlgebra A₀) A₀ q at hu
  refine Submodule.span_induction (p := fun z _ ↦ teActElem he_m he_d he_i F ρ M i z m ∈
      (teCell he_m he_d F ρ M i).grading (p + q + F.K.deg i)) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add, LinearMap.add_apply]; exact add_mem h1 h2)
    (fun c _ _ h ↦ by rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ c h) hu
  rintro _ ⟨a, b, r', s, hr', hs, hab, rfl⟩
  obtain ⟨r, rfl⟩ := (Env.lo A₀).surjective r'
  have hr : r ∈ A₀.grading a := by
    have := ((opposite R A₀).mem_grading_iff a (Env.lo A₀ r)).mp hr'; rwa [Env.equiv_lo] at this
  change teActElem he_m he_d he_i F ρ M i (Env.pt A₀ r s) m ∈ _
  rw [teActElem_pt]
  refine Submodule.subset_span ⟨p + a, b + F.K.deg i, _, _, ?_, ?_, by omega, rfl⟩
  · change op (Env.tw A₀ (F.K.deg i) r * e₀ (F.vL i)) • m ∈ M.grading (p + a)
    rw [Env.tw_of_mem A₀ _ hr, smul_mul_assoc,
      show op (((a * F.K.deg i).negOnePow : ℤ) • (r * e₀ (F.vL i))) =
        ((a * F.K.deg i).negOnePow : ℤ) • op (r * e₀ (F.vL i)) from rfl, smul_assoc]
    exact Submodule.smul_of_tower_mem _ _ (M.mem_grading_congr (by omega)
      (M.smul_mem p (a + 0) m (r * e₀ (F.vL i)) hm (SetLike.mul_mem_graded hr (he_m _))))
  · change ρ.toAlgebraHom (e₀ (F.vR i) * s) ∈ A.grading (b + F.K.deg i + -F.K.deg i)
    exact (show 0 + b = b + F.K.deg i + -F.K.deg i by omega) ▸
      ρ.map_grading _ _ (SetLike.mul_mem_graded (he_m _) hs)

lemma teActElem_d (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (i : ι) {p : ℤ} {m : M.M} (hm : m ∈ M.grading p)
    (u : (Env.E A₀).A) :
    (teCell he_m he_d F ρ M i).d (teActElem he_m he_d he_i F ρ M i u m) =
      teActElem he_m he_d he_i F ρ M i u (M.d m) +
      ((p + F.K.deg i).negOnePow : ℤ) • teActElem he_m he_d he_i F ρ M i ((Env.E A₀).d u) m := by
  induction u using Env.induction_pt A₀ with
  | h0 => simp [smul_zero]
  | hadd _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, smul_add, h1, h2]; abel
  | hpt a b r s hr hs =>
    let L := idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)
    let P := (idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR i))) (ρ.map_grading 0 _ (he_m _))
      ((ρ.map_d _).symm.trans (by rw [he_d, map_zero]))).shift (-F.K.deg i)
    let mkM : A₀.A → M.M → L.M := fun r₀ z ↦ ⟨op (r₀ * e₀ (F.vL i)) • z, by
      change op _ • op _ • z = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩
    let mkY : A₀.A → P.M := fun s₀ ↦ ⟨ρ.toAlgebraHom (e₀ (F.vR i) * s₀), by
      change ρ.toAlgebraHom _ * _ = _; rw [← map_mul, ← mul_assoc, he_i]⟩
    have hpt : ∀ {c : ℤ} {r₀ : A₀.A} (hr₀ : r₀ ∈ A₀.grading c) (s₀ : A₀.A) (z : M.M),
        teActElem he_m he_d he_i F ρ M i (Env.pt A₀ r₀ s₀) z =
          ((c * F.K.deg i).negOnePow : ℤ) • (mkM r₀ z ⊗ₜ[R] mkY s₀) := by
      intro c r₀ hr₀ s₀ z; rw [teActElem_pt, TensorProduct.smul_tmul']
      refine congrArg (· ⊗ₜ[R] _) (Subtype.ext ?_)
      change op (Env.tw A₀ _ r₀ * _) • z = ((c * F.K.deg i).negOnePow : ℤ) • _
      rw [Env.tw_of_mem A₀ _ hr₀, smul_mul_assoc,
        show op (((c * F.K.deg i).negOnePow : ℤ) • (r₀ * e₀ (F.vL i))) =
          ((c * F.K.deg i).negOnePow : ℤ) • op (r₀ * e₀ (F.vL i)) from rfl, smul_assoc]
    have hdm : L.d (mkM r m) = mkM r (M.d m) + (p.negOnePow : ℤ) • mkM (A₀.d r) m := Subtype.ext (by
      change M.d (op (r * e₀ (F.vL i)) • m) = op _ • M.d m + (p.negOnePow : ℤ) • op _ • m
      rw [M.leibniz p (a + 0) m _ hm (SetLike.mul_mem_graded hr (he_m _)),
        A₀.leibniz a 0 r _ hr (he_m _), he_d, mul_zero, smul_zero, add_zero])
    have hdy : P.d (mkY s) = ((F.K.deg i).negOnePow : ℤ) • mkY (A₀.d s) := Subtype.ext (by
      change ((-F.K.deg i).negOnePow : ℤ) • A.d (ρ.toAlgebraHom (e₀ (F.vR i) * s)) =
        ((F.K.deg i).negOnePow : ℤ) • ρ.toAlgebraHom (e₀ (F.vR i) * A₀.d s)
      rw [fte_negOnePow_neg, ← ρ.map_d, A₀.leibniz 0 b _ s (he_m _) hs, he_d, zero_mul, zero_add,
        Int.negOnePow_zero, Units.val_one, one_zsmul])
    have hm_m : mkM r m ∈ L.grading (p + a) :=
      M.mem_grading_congr (by omega) (M.smul_mem p (a + 0) m _ hm (SetLike.mul_mem_graded hr (he_m _)))
    rw [Env.pt_d A₀ hr s, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      hpt hr s m, hpt hr s (M.d m), hpt (A₀.d_mem a r hr) s m, hpt hr (A₀.d s) m, map_zsmul]
    change ((a * F.K.deg i).negOnePow : ℤ) • (extG L P).d (mkM r m ⊗ₜ[R] mkY s) = _
    rw [extG_d_tmul L P hm_m, hdm, hdy]
    simp only [TensorProduct.add_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      smul_add, smul_smul, ← fte_negOnePow_add, add_assoc]
    have hs1 : ((a * F.K.deg i + p).negOnePow : ℤ) =
        (p + (F.K.deg i + (a + 1) * F.K.deg i)).negOnePow := env_negOnePow_val_eq ⟨-F.K.deg i, by ring⟩
    have hs2 : ((a * F.K.deg i + (p + (a + F.K.deg i))).negOnePow : ℤ) =
        (p + (F.K.deg i + (a + a * F.K.deg i))).negOnePow := env_negOnePow_val_eq ⟨0, by ring⟩
    rw [hs1, hs2]

lemma teActElem_mul_delta (he_m he_d he_i) (F : FreeExtData A₀ e₀ ι) (ρ : A₀.Hom A)
    (M : DifferentialGradedModule.{0, 0, 0} A₀) (j i : ι) {u : (Env.E A₀).A}
    (hu : u ∈ (Env.E A₀).grading (F.K.deg i - F.K.deg j + 1)) (v : (Env.E A₀).A)
    {p : ℤ} {m : M.M} (hm : m ∈ M.grading p) :
    teDelta he_m he_d he_i F ρ M j i u (teActElem he_m he_d he_i F ρ M i v m) =
      (p.negOnePow : ℤ) • teActElem he_m he_d he_i F ρ M j (u * (F.K.f i * v)) m := by
  change u ∈ tensorProductGrading (oppAlgebra A₀) A₀ _ at hu
  refine Submodule.span_induction (p := fun z _ ↦ teDelta he_m he_d he_i F ρ M j i z
      (teActElem he_m he_d he_i F ρ M i v m) =
      (p.negOnePow : ℤ) • teActElem he_m he_d he_i F ρ M j (z * (F.K.f i * v)) m)
    ?_ (by simp [teDelta, smul_zero])
    (fun _ _ _ _ h1 h2 ↦ by
      simp only [teDelta, LinearMap.comp_apply, map_add, LinearMap.add_apply, add_mul, smul_add]
      exact congrArg₂ (· + ·) h1 h2)
    (fun c _ _ h ↦ by
      dsimp only [teDelta, LinearMap.comp_apply] at h ⊢
      simp only [map_smul, LinearMap.smul_apply, smul_mul_assoc, h, smul_comm c]) hu
  rintro _ ⟨a₁, b₁, r₁', s₁, hr₁', hs₁, hab₁, rfl⟩
  obtain ⟨r₁, rfl⟩ := (Env.lo A₀).surjective r₁'
  have hr₁ : r₁ ∈ A₀.grading a₁ := by
    have := ((opposite R A₀).mem_grading_iff a₁ (Env.lo A₀ r₁)).mp hr₁'; rwa [Env.equiv_lo] at this
  induction v using Env.induction_pt A₀ with
  | h0 => simp [teDelta, smul_zero]
  | hadd _ _ h1 h2 =>
    simp only [map_add, LinearMap.add_apply, mul_add, smul_add]; exact congrArg₂ (· + ·) h1 h2
  | hpt a₂ b₂ r₂ s₂ hr₂ hs₂ =>
    have hmr₂ : (⟨op (Env.tw A₀ (F.K.deg i) r₂ * e₀ (F.vL i)) • m, by
        change op _ • op _ • m = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ :
        (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).M) ∈
        (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)).grading (p + a₂) := by
      change op (Env.tw A₀ _ r₂ * _) • m ∈ M.grading (p + a₂)
      rw [Env.tw_of_mem A₀ _ hr₂, smul_mul_assoc,
        show op (((a₂ * F.K.deg i).negOnePow : ℤ) • (r₂ * e₀ (F.vL i))) =
          ((a₂ * F.K.deg i).negOnePow : ℤ) • op (r₂ * e₀ (F.vL i)) from rfl, smul_assoc]
      exact Submodule.smul_of_tower_mem _ _ (M.mem_grading_congr (by omega)
        (M.smul_mem p (a₂ + 0) m (r₂ * e₀ (F.vL i)) hm (SetLike.mul_mem_graded hr₂ (he_m _))))
    change teDelta0 he_m he_d he_i F ρ M j i (Env.pt A₀ r₁ s₁)
        (tePar he_m he_d F ρ M i (teActElem he_m he_d he_i F ρ M i (Env.pt A₀ r₂ s₂) m)) =
      (p.negOnePow : ℤ) • teActElem he_m he_d he_i F ρ M j
        (Env.pt A₀ r₁ s₁ * (F.K.f i * Env.pt A₀ r₂ s₂)) m
    rw [teActElem_pt, F.f_eq i, Env.pt_mul_of_zero A₀ (he_m _) (he_m _),
      Env.pt_mul A₀ hr₁ hs₁ (by simpa using SetLike.mul_mem_graded hr₂ (he_m _))
        (by simpa using SetLike.mul_mem_graded (he_m _) hs₂),
      Units.smul_def, map_zsmul, LinearMap.smul_apply, teActElem_pt]
    change teDelta0 he_m he_d he_i F ρ M j i (Env.pt A₀ r₁ s₁)
      (fdParity (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)) ⟨_, _⟩ ⊗ₜ[R] _) = _
    rw [fdParity_of_mem (idemCorner M (e₀ (F.vL i)) (he_m _) (he_d _)) hmr₂,
      ← TensorProduct.smul_tmul', map_zsmul, teDelta0_pt]
    have hr21 : r₂ * e₀ (F.vL i) * r₁ ∈ A₀.grading (a₂ + a₁) :=
      (show a₂ + 0 + a₁ = a₂ + a₁ by omega) ▸
        SetLike.mul_mem_graded (SetLike.mul_mem_graded hr₂ (he_m _)) hr₁
    have h1 : (⟨op (Env.tw A₀ (F.K.deg j) r₁ * e₀ (F.vL j)) •
          op (Env.tw A₀ (F.K.deg i) r₂ * e₀ (F.vL i)) • m, by
            change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ :
          (idemCorner M (e₀ (F.vL j)) (he_m _) (he_d _)).M) =
        ((a₁ * F.K.deg j).negOnePow : ℤ) • ((a₂ * F.K.deg i).negOnePow : ℤ) •
          ⟨op (r₂ * e₀ (F.vL i) * r₁ * e₀ (F.vL j)) • m, by
            change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ := Subtype.ext (by
      change op (Env.tw A₀ _ r₁ * _) • op (Env.tw A₀ _ r₂ * _) • m =
        ((a₁ * F.K.deg j).negOnePow : ℤ) • ((a₂ * F.K.deg i).negOnePow : ℤ) • _
      rw [Env.tw_of_mem A₀ _ hr₁, Env.tw_of_mem A₀ _ hr₂]
      simp only [smul_mul_assoc, show ∀ (c : ℤ) (a : A₀.A), op (c • a) = c • op a from fun _ _ ↦ rfl,
        smul_assoc, smul_comm (op (r₁ * e₀ (F.vL j))), ← mul_smul, ← op_mul, mul_assoc])
    have h2 : (⟨op (Env.tw A₀ (F.K.deg j) (r₂ * e₀ (F.vL i) * r₁) * e₀ (F.vL j)) • m, by
            change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ :
          (idemCorner M (e₀ (F.vL j)) (he_m _) (he_d _)).M) =
        (((a₂ + a₁) * F.K.deg j).negOnePow : ℤ) •
          ⟨op (r₂ * e₀ (F.vL i) * r₁ * e₀ (F.vL j)) • m, by
            change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, he_i]⟩ := Subtype.ext (by
      change op (Env.tw A₀ _ (r₂ * e₀ (F.vL i) * r₁) * _) • m = (((a₂ + a₁) * F.K.deg j).negOnePow : ℤ) • _
      rw [Env.tw_of_mem A₀ _ hr21, smul_mul_assoc,
        show ∀ (c : ℤ) (a : A₀.A), op (c • a) = c • op a from fun _ _ ↦ rfl, smul_assoc])
    have hY : (⟨ρ.toAlgebraHom (e₀ (F.vR j) * s₁) * ρ.toAlgebraHom (e₀ (F.vR i) * s₂), by
          change ρ.toAlgebraHom _ * (_ * _) = _
          rw [← mul_assoc (ρ.toAlgebraHom (e₀ (F.vR j))), ← map_mul, ← mul_assoc (e₀ (F.vR j)), he_i]⟩ :
          ((idemRightProj A (ρ.toAlgebraHom (e₀ (F.vR j))) _ _).shift (-F.K.deg j)).M) =
        ⟨ρ.toAlgebraHom (e₀ (F.vR j) * (s₁ * (e₀ (F.vR i) * s₂))), by
          change ρ.toAlgebraHom _ * _ = _; rw [← map_mul, ← mul_assoc (e₀ (F.vR j)), he_i]⟩ :=
      Subtype.ext (by change ρ.toAlgebraHom _ * ρ.toAlgebraHom _ = _; rw [← map_mul, mul_assoc])
    rw [h1, h2]; simp only [← TensorProduct.smul_tmul', smul_smul, ← fte_negOnePow_add]
    exact congrArg₂ (· • ·) (env_negOnePow_val_eq ⟨0, by
      have := congrArg (· * a₂) hab₁; ring_nf at this ⊢; linarith⟩) (congrArg (_ ⊗ₜ[R] ·) hY)

lemma prodDGGrading_isInternal {M₁ M₂ : Type} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (gr₁ : ℤ → Submodule R M₁) (gr₂ : ℤ → Submodule R M₂)
    [DirectSum.Decomposition gr₁] [DirectSum.Decomposition gr₂] :
    DirectSum.IsInternal (fun n ↦ (gr₁ n).prod (gr₂ n)) := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, eq_top_iff.mpr fun ⟨x₁, x₂⟩ _ ↦ ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s z hz hsum n hn
    apply Prod.ext
    · exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        (DirectSum.Decomposition.isInternal gr₁).submodule_iSupIndep s (fun m ↦ (z m).1)
        (fun m hm ↦ (hz m hm).1) (by simpa [Prod.fst_sum] using congrArg Prod.fst hsum) n hn
    · exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
        (DirectSum.Decomposition.isInternal gr₂).submodule_iSupIndep s (fun m ↦ (z m).2)
        (fun m hm ↦ (hz m hm).2) (by simpa [Prod.snd_sum] using congrArg Prod.snd hsum) n hn
  · have h1 : (x₁, (0 : M₂)) = ∑ m ∈ (DirectSum.decompose gr₁ x₁).support,
        ((DirectSum.decompose gr₁ x₁ m : M₁), (0 : M₂)) :=
      Prod.ext (by simp [Prod.fst_sum, DirectSum.sum_support_decompose]) (by simp [Prod.snd_sum])
    have h2 : ((0 : M₁), x₂) = ∑ m ∈ (DirectSum.decompose gr₂ x₂).support,
        ((0 : M₁), (DirectSum.decompose gr₂ x₂ m : M₂)) :=
      Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, DirectSum.sum_support_decompose])
    rw [show (x₁, x₂) = (x₁, 0) + (0, x₂) from by simp, h1, h2]
    exact add_mem (Submodule.sum_mem _ fun m _ ↦ Submodule.mem_iSup_of_mem m ⟨SetLike.coe_mem _, zero_mem _⟩)
      (Submodule.sum_mem _ fun m _ ↦ Submodule.mem_iSup_of_mem m ⟨zero_mem _, SetLike.coe_mem _⟩)

/-- Tensoring an acyclic `groundDGA R`-module with a `FiniteDirectedDGA R` yields an acyclic complex. -/
lemma acyclic_extG_of_fd (C : FiniteDirectedDGA R)
    (M : DifferentialGradedModule.{0, 0, 0} (groundDGA R))
    (hM : ∀ n m, m ∈ M.grading (n + 1) → M.d m = 0 → ∃ y ∈ M.grading n, M.d y = m) :
    let X := extG M (restrictScalars (baseHom C.toDGA) (regularModule C.toDGA))
    ∀ n x, x ∈ X.grading (n + 1) → X.d x = 0 → ∃ y ∈ X.grading n, X.d y = x := by
  intro X
  let P := restrictScalars (baseHom C.toDGA) (regularModule C.toDGA)
  let coord (α : Fin C.dim) : X.M →ₗ[R] M.M := TensorProduct.lift
    (LinearMap.mk₂ R (fun (m : M.M) (a : C.toDGA.A) ↦ C.basis.repr a α • m)
      (fun _ _ _ ↦ smul_add _ _ _) (fun r _ _ ↦ smul_comm _ r _)
      (fun _ _ _ ↦ by rw [map_add, Finsupp.add_apply, add_smul])
      (fun r _ _ ↦ by rw [map_smul, Finsupp.smul_apply, smul_assoc]))
  have haux : ∀ (t : ℕ) (n : ℤ) (x : X.M), x ∈ X.grading (n + 1) → X.d x = 0 →
      (∀ α : Fin C.dim, C.basisDeg α < C.maxDeg + 1 - t → coord α x = 0) →
      ∃ y ∈ X.grading n, X.d y = x ∧ ∀ α : Fin C.dim, C.basisDeg α < C.maxDeg + 1 - t → coord α y = 0 := by
    have hsum : ∀ x : X.M, x = ∑ α : Fin C.dim, coord α x ⊗ₜ[R] C.basis α := fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul m a =>
        conv_lhs => rw [← C.basis.sum_repr a]
        rw [TensorProduct.tmul_sum]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        change m ⊗ₜ[R] (C.basis.repr a α • C.basis α) = (C.basis.repr a α • m) ⊗ₜ[R] C.basis α
        rw [TensorProduct.smul_tmul]
      | add x y hx hy =>
        conv_lhs => rw [hx, hy]
        simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    have hcb : ∀ (α β : Fin C.dim) (m : M.M), coord α (m ⊗ₜ[R] C.basis β) = if α = β then m else 0 := fun α β m ↦ by
      change C.basis.repr (C.basis β) α • m = _
      rw [C.basis.repr_self, Finsupp.single_apply]
      by_cases h : β = α
      · subst h; simp
      · simp [h, Ne.symm h]
    have hcm : ∀ (α : Fin C.dim) (n : ℤ) (x : X.M), x ∈ X.grading n → coord α x ∈ M.grading (n - C.basisDeg α) := by
      intro α n x hx
      refine Submodule.span_induction (p := fun z _ ↦ coord α z ∈ M.grading (n - C.basisDeg α)) ?_
        (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
        (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hx
      rintro _ ⟨p, q, m, a, hm, ha, hpq, rfl⟩
      change C.basis.repr a α • m ∈ _
      by_cases h0 : C.basis.repr a α = 0
      · rw [h0, zero_smul]; exact zero_mem _
      · have hdeg : C.basisDeg α = q := (C.mem_grading_iff_basis q a).mp ha α h0
        exact Submodule.smul_mem _ _ (M.mem_grading_congr (by omega) hm)
    have hcd : ∀ (k : ℤ) (α : Fin C.dim) (x : X.M), C.basisDeg α = k →
        (∀ β, C.basisDeg β < k → coord β x = 0) → coord α (X.d x) = M.d (coord α x) := by
      intro k α x hα hx0
      conv_lhs => rw [hsum x]
      rw [map_sum, map_sum, Finset.sum_eq_single α]
      · induction coord α x using DirectSum.Decomposition.inductionOn M.grading with
        | zero => simp
        | add _ _ h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
        | @homogeneous p m =>
          rw [extG_d_tmul M P m.2, map_add, map_zsmul, hcb, ite_eq_left rfl]
          have hd0 : C.basis.repr (C.toDGA.d (C.basis α)) α = 0 := by
            by_contra hne
            have := (C.mem_grading_iff_basis _ _).mp (C.toDGA.d_mem _ _ (C.basis_mem α)) α hne; omega
          change M.d m.1 + _ • (C.basis.repr (C.toDGA.d (C.basis α)) α • m.1) = M.d m.1
          rw [hd0, zero_smul, smul_zero, add_zero]
      · intro β _ hβα
        by_cases hlt : C.basisDeg β < k
        · rw [hx0 β hlt, TensorProduct.zero_tmul, map_zero, map_zero]
        · induction coord β x using DirectSum.Decomposition.inductionOn M.grading with
          | zero => simp
          | add _ _ h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2, add_zero]
          | @homogeneous p m =>
            rw [extG_d_tmul M P m.2, map_add, map_zsmul, hcb, ite_eq_right hβα.symm, zero_add]
            have hd0 : C.basis.repr (C.toDGA.d (C.basis β)) α = 0 := by
              by_contra hne
              have := (C.mem_grading_iff_basis _ _).mp (C.toDGA.d_mem _ _ (C.basis_mem β)) α hne; omega
            change _ • (C.basis.repr (C.toDGA.d (C.basis β)) α • m.1) = 0
            rw [hd0, zero_smul, smul_zero]
      · simp
    intro t; induction t with
    | zero =>
      intro n x _ _ hx0
      exact ⟨0, zero_mem _, by rw [map_zero, hsum x]; exact (Finset.sum_eq_zero fun α _ ↦ by
        rw [hx0 α (by have := C.basisDeg_le_maxDeg α; omega), TensorProduct.zero_tmul]).symm,
        fun _ _ ↦ map_zero _⟩
    | succ t ih =>
      intro n x hxm hxd hx0
      let k : ℤ := C.maxDeg + 1 - (t + 1)
      have htop : ∀ α : Fin C.dim, C.basisDeg α = k → ∃ m ∈ M.grading (n - k), M.d m = coord α x := fun α hα ↦
        hM (n - k) (coord α x) (M.mem_grading_congr (by omega) (hα ▸ hcm α (n + 1) x hxm))
          (by rw [← hcd k α x hα (by simpa [k] using hx0), hxd, map_zero])
      let y₁ : X.M := ∑ α : Fin C.dim, (if h : C.basisDeg α = k then (htop α h).choose else 0) ⊗ₜ[R] C.basis α
      have hy₁c : ∀ α, coord α y₁ = if h : C.basisDeg α = k then (htop α h).choose else 0 := fun α ↦ by
        simp only [y₁, map_sum, hcb, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hy₁m : y₁ ∈ X.grading n := Submodule.sum_mem _ fun α _ ↦ by
        split_ifs with h
        · exact Submodule.subset_span ⟨n - k, k, _, _, (htop α h).choose_spec.1, h ▸ C.basis_mem α, by omega, rfl⟩
        · simp
      have hx'0 : ∀ α, C.basisDeg α < C.maxDeg + 1 - t → coord α (x - X.d y₁) = 0 := fun α hα ↦ by
        rw [map_sub]
        by_cases hlt : C.basisDeg α < k
        · rw [hx0 α (by omega), hcd (C.basisDeg α) α y₁ rfl (fun β hβ ↦ by
            rw [hy₁c, dite_eq_right (by omega)]), hy₁c, dite_eq_right (by omega), map_zero, sub_self]
        · have heq : C.basisDeg α = k := by omega
          rw [hcd k α y₁ heq (fun β hβ ↦ by rw [hy₁c, dite_eq_right (by omega)]),
            hy₁c, dite_eq_left heq, (htop α heq).choose_spec.2, sub_self]
      obtain ⟨y₂, hy₂m, hy₂d, hy₂0⟩ := ih n (x - X.d y₁) (sub_mem hxm (X.d_mem n y₁ hy₁m))
        (by rw [map_sub, hxd, show X.d (X.d y₁) = 0 from LinearMap.congr_fun X.d_comp_d y₁, sub_self]) hx'0
      exact ⟨y₁ + y₂, add_mem hy₁m hy₂m, by rw [map_add, hy₂d, add_sub_cancel], fun α hα ↦ by
        rw [map_add, hy₁c, dite_eq_right (by omega), hy₂0 α (by omega), add_zero]⟩
  intro n x hxm hxd
  let lo : ℤ := -(Finset.univ.sup (fun α : Fin C.dim ↦ (-C.basisDeg α).toNat) : ℕ)
  obtain ⟨y, hym, hyd, _⟩ := haux (C.maxDeg + 1 - lo).toNat n x hxm hxd fun α hα ↦
    absurd hα (by
      have h1 : (-C.basisDeg α).toNat ≤ Finset.univ.sup (fun α : Fin C.dim ↦ (-C.basisDeg α).toNat) :=
        Finset.le_sup (f := fun α : Fin C.dim ↦ (-C.basisDeg α).toNat) (Finset.mem_univ α)
      omega)
  exact ⟨y, hym, hyd⟩

end TwistExt

section IndSqz

variable {C : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {idemC : Fin n → C.A}
  (hC_m : ∀ v, idemC v ∈ C.grading 0) (hC_d : ∀ v, C.d (idemC v) = 0)
  (hC_i : ∀ v, idemC v * idemC v = idemC v)
  {ι : Type} [Fintype ι] [DecidableEq ι] (F_C : FreeExtData C idemC ι)
  (hsq : ∀ i j (c : C.A), idemC (F_C.vR i) * c * idemC (F_C.vL j) = 0)
  (d : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)) →ₗ[R]
    SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K)))
  (hd_fst : ∀ x, (d x).fst =
    C.d x.fst + ∑ i, envAct C (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
  (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
  (hd_sq : d.comp d = 0)
  (hd_mem : ∀ k x, x ∈ (SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K))) k →
    d x ∈ (SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K))) (k + 1))
  (hd_leib : ∀ p q x y,
    x ∈ (SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K))) p →
    y ∈ (SquareZeroExtCarrier.grading C (bimOf (TwistCol.module F_C.K))) q →
    d (x * y) = d x * y + (p.negOnePow : ℤ) • (x * d y))

private abbrev sqzB := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
private abbrev sqzI := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
private abbrev sqzGen (i : ι) : (sqzB F_C d hd_sq hd_mem hd_leib).A := ⟨0, TwistCol.gen F_C.K i⟩

include hC_m hsq in
lemma sqz_proj_snd_eq_zero (i : ι)
    {y : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))}
    (hy : (⟨idemC (F_C.vR i), 0⟩ : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))) * y = y) :
    y.snd = 0 := by
  have hydec : y = ⟨y.fst, 0⟩ + ⟨0, y.snd⟩ :=
    SquareZeroExtCarrier.ext (add_zero _).symm (zero_add _).symm
  have h1 : y = (⟨idemC (F_C.vR i), 0⟩ : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))) *
      ⟨y.fst, 0⟩ := by
    calc y = ⟨idemC (F_C.vR i), 0⟩ * (⟨y.fst, 0⟩ + ⟨0, y.snd⟩) := by rw [← hydec, hy]
      _ = ⟨idemC (F_C.vR i), 0⟩ * ⟨y.fst, 0⟩ := by
          rw [mul_add, sqz_idem_vR_mul_snd hC_m F_C hsq i y.snd, add_zero]
  rw [h1, SquareZeroExtCarrier.mul_snd, SquareZeroExtCarrier.leftAct_zero_right,
    zero_add]
  exact smul_zero _

include hC_m hsq in
lemma sqz_proj_eq_incl (i : ι)
    {y : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))}
    (hy : (⟨idemC (F_C.vR i), 0⟩ : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))) * y = y) :
    y = ⟨y.fst, 0⟩ :=
  SquareZeroExtCarrier.ext rfl (sqz_proj_snd_eq_zero hC_m F_C hsq i hy)

include hC_m hsq in
lemma sqz_proj_mul_snd (i : ι)
    {y : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))}
    (hy : (⟨idemC (F_C.vR i), 0⟩ : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))) * y = y)
    (k : (bimOf (TwistCol.module F_C.K)).rightModule.M) :
    y * ⟨0, k⟩ = 0 := by
  have hfst : (y * ⟨0, k⟩).fst = 0 := mul_zero _
  have heq : y * ⟨0, k⟩ = ⟨0, (y * ⟨0, k⟩).snd⟩ := SquareZeroExtCarrier.ext hfst rfl
  rw [← hy, mul_assoc, heq, sqz_idem_vR_mul_snd hC_m F_C hsq i]

include hd_fst hd_snd in
lemma sqz_d_of_snd_zero {y : SquareZeroExtCarrier C (bimOf (TwistCol.module F_C.K))}
    (hy : y.snd = 0) : d y = ⟨C.d y.fst, 0⟩ := by
  apply SquareZeroExtCarrier.ext
  · rw [hd_fst, hy]
    have h0 : ∀ i, TwistCol.ent F_C.K
        (0 : (bimOf (TwistCol.module F_C.K)).rightModule.M) i = 0 := fun _ ↦ rfl
    simp [h0, map_zero]
  · rw [hd_snd, hy, map_zero]

include hC_m in
lemma sqz_d_gen_eq (i : ι) :
    (twistedSqzDGA F_C d hd_sq hd_mem hd_leib).d ⟨0, TwistCol.gen F_C.K i⟩ =
      (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib).toAlgebraHom (F_C.ω i) +
      ∑ j, envActAlong C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib).toAlgebraHom
        (F_C.K.deg j) ⟨0, TwistCol.gen F_C.K j⟩ (F_C.K.δ j i) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  have h2 := sqz_snd_eq_sum F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
    (∑ j, op (F_C.K.δ j i) • TwistCol.gen F_C.K j)
  have h3 : (∑ l, envActAlong C incl.toAlgebraHom (F_C.K.deg l) ⟨0, TwistCol.gen F_C.K l⟩
      (TwistCol.ent F_C.K (∑ j, op (F_C.K.δ j i) • TwistCol.gen F_C.K j) l)) =
      ∑ j, envActAlong C incl.toAlgebraHom (F_C.K.deg j) ⟨0, TwistCol.gen F_C.K j⟩ (F_C.K.δ j i) := by
    refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
    rw [TwistCol.ent_sum, Finset.sum_apply, Finset.sum_eq_single l]
    · rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_same, F_C.K.δ_left]
    · intro j _ hjl; rw [TwistCol.ent_smul, TwistCol.ent_gen, Pi.single_eq_of_ne' hjl, zero_mul]
    · simp
  calc (B.d ⟨0, TwistCol.gen F_C.K i⟩ : B.A)
      = ⟨F_C.ω i, ∑ j, op (F_C.K.δ j i) • TwistCol.gen F_C.K j⟩ :=
          sqz_d_gen hC_m F_C d hd_fst hd_snd i
    _ = (⟨F_C.ω i, 0⟩ : B.A) + ⟨0, ∑ j, op (F_C.K.δ j i) • TwistCol.gen F_C.K j⟩ :=
          SquareZeroExtCarrier.ext (add_zero _).symm (zero_add _).symm
    _ = _ := by rw [h2, h3]; rfl

include hsq in
lemma sqz_teActElem_omega_zero (M : DifferentialGradedModule.{0, 0, 0} C)
    (l j : ι) (c : C.A) (u : (Env.E C).A) (m : M.M) :
    teActElem hC_m hC_d hC_i F_C
      (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M j
      (F_C.K.f j * u) (op (F_C.ω l * c) • m) = 0 := by
  induction u using Env.induction_pt C with
  | h0 => simp [mul_zero, map_zero]
  | hadd _ _ h1 h2 => simp only [mul_add, map_add, LinearMap.add_apply, h1, h2, add_zero]
  | hpt a b r s hr hs =>
    rw [F_C.f_eq, Env.pt_mul C (hC_m _) (hC_m _) hr hs, zero_mul, add_zero,
      Int.negOnePow_zero, one_smul, teActElem_pt]
    have hL : (⟨op (Env.tw C (F_C.K.deg j) (r * idemC (F_C.vL j)) * idemC (F_C.vL j)) •
          op (F_C.ω l * c) • m, by
          change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, hC_i]⟩ :
        (idemCorner M (idemC (F_C.vL j)) (hC_m _) (hC_d _)).M) = 0 := by
      apply Subtype.ext
      have hrm : r * idemC (F_C.vL j) ∈ C.grading a := by
        simpa using SetLike.mul_mem_graded hr (hC_m (F_C.vL j))
      change op (Env.tw C (F_C.K.deg j) (r * idemC (F_C.vL j)) * idemC (F_C.vL j)) •
        op (F_C.ω l * c) • m = 0
      rw [Env.tw_of_mem C _ hrm, smul_mul_assoc,
        show op (((a * F_C.K.deg j).negOnePow : ℤ) • (r * idemC (F_C.vL j) * idemC (F_C.vL j))) =
          ((a * F_C.K.deg j).negOnePow : ℤ) • op (r * idemC (F_C.vL j) * idemC (F_C.vL j)) from rfl,
        smul_assoc, ← mul_smul, ← op_mul]
      have h0 : F_C.ω l * c * (r * idemC (F_C.vL j) * idemC (F_C.vL j)) = 0 := by
        calc F_C.ω l * c * (r * idemC (F_C.vL j) * idemC (F_C.vL j))
            = F_C.ω l * (idemC (F_C.vR l) * (c * r) * idemC (F_C.vL j)) * idemC (F_C.vL j) := by
                simp only [mul_assoc, ← mul_assoc (F_C.ω l) (idemC (F_C.vR l)), F_C.ω_right]
          _ = 0 := by rw [hsq l j (c * r), mul_zero, zero_mul]
      rw [h0, MulOpposite.op_zero, zero_smul, smul_zero]
    rw [hL, TensorProduct.zero_tmul]

/-- The `ω`-twist map `M ⊗_C K_C ⊗_C B →ₗ[R] M` sending `m ⊗_i y ↦ op (ω_i * y.fst) • fdParity m`. -/
def indSqzOmegaCell (M : DifferentialGradedModule.{0, 0, 0} C) (i : ι) :
    (teCell hC_m hC_d F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i).M →ₗ[R] M.M :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun m y ↦ op (F_C.ω i * y.1.fst) • fdParity M m.1)
    (fun _ _ _ ↦ by
      change op _ • fdParity M (_ + _) = _
      rw [map_add, smul_add])
    (fun r _ _ ↦ by
      change op _ • fdParity M (r • _) = r • _
      rw [map_smul, smul_comm])
    (fun _ _ _ ↦ by
      change op (F_C.ω i * (_ + _)) • _ = _
      rw [mul_add, MulOpposite.op_add, add_smul])
    (fun r _ _ ↦ by
      change op (F_C.ω i * (r • _)) • _ = _
      rw [mul_smul_comm, op_smul, smul_assoc]))

def indSqzOmega (M : DifferentialGradedModule.{0, 0, 0} C) :
    (twistExtMod hC_m hC_d hC_i F_C
      (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M).M →ₗ[R] M.M where
  toFun t := ∑ i, indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M i (t i)
  map_add' t₁ t₂ := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ map_add _ _ _
  map_smul' r t := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      map_smul (indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M i) r (t i)

lemma indSqzOmega_single (M : DifferentialGradedModule.{0, 0, 0} C) (i : ι) (m y) :
    indSqzOmega hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M
      (teSingle hC_m hC_d hC_i F_C
        (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i m y) =
      op (F_C.ω i * y.1.fst) • fdParity M m.1 := by
  change ∑ j, indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M j
    (Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C _ M k).M) i (m ⊗ₜ[R] y) j) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]; rfl
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

lemma indSqzOmegaCell_teActElem (M : DifferentialGradedModule.{0, 0, 0} C)
    (i : ι) (u : (Env.E C).A) {p : ℤ} {m : M.M} (hm : m ∈ M.grading p) :
    indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M i
      (teActElem hC_m hC_d hC_i F_C
        (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i u m) =
      (p.negOnePow : ℤ) • op (envAct C (F_C.K.deg i + 1) (F_C.ω i) u) • m := by
  induction u using Env.induction_pt C with
  | h0 => simp [MulOpposite.op_zero]
  | hadd _ _ h1 h2 =>
    simp only [map_add, LinearMap.add_apply, MulOpposite.op_add, add_smul, smul_add, h1, h2]
  | hpt a _ r s hr _ =>
    rw [teActElem_pt, envAct_pt_of_mem C _ _ hr s]
    change op (F_C.ω i * (idemC (F_C.vR i) * s)) •
        fdParity M (op (Env.tw C (F_C.K.deg i) r * idemC (F_C.vL i)) • m) = _
    have hrm : op (r * idemC (F_C.vL i)) • m ∈ M.grading (p + a) :=
      M.mem_grading_congr (by omega) (M.smul_mem p (a + 0) m _ hm (SetLike.mul_mem_graded hr (hC_m _)))
    rw [Env.tw_of_mem C _ hr, smul_mul_assoc,
      show op (((a * F_C.K.deg i).negOnePow : ℤ) • (r * idemC (F_C.vL i))) =
        ((a * F_C.K.deg i).negOnePow : ℤ) • op (r * idemC (F_C.vL i)) from rfl,
      smul_assoc, map_zsmul, fdParity_of_mem M hrm, smul_comm (op (F_C.ω i * _)),
      smul_comm (op (F_C.ω i * _)), ← mul_smul (op (F_C.ω i * _)), ← op_mul,
      show op (((a * (F_C.K.deg i + 1)).negOnePow : ℤ) • (r * F_C.ω i * s)) =
        ((a * (F_C.K.deg i + 1)).negOnePow : ℤ) • op (r * F_C.ω i * s) from rfl,
      smul_assoc, smul_smul, smul_smul, ← fte_negOnePow_add, ← fte_negOnePow_add]
    refine congrArg₂ (· • ·) (env_negOnePow_val_eq ⟨0, by ring⟩) (congrArg (fun x ↦ op x • m) ?_)
    calc r * idemC (F_C.vL i) * (F_C.ω i * (idemC (F_C.vR i) * s))
        = r * (idemC (F_C.vL i) * F_C.ω i) * idemC (F_C.vR i) * s := by simp only [mul_assoc]
      _ = r * (F_C.ω i * idemC (F_C.vR i)) * s := by rw [F_C.ω_left]; simp only [mul_assoc]
      _ = r * F_C.ω i * s := by rw [F_C.ω_right]

lemma indSqzOmega_smul (M : DifferentialGradedModule.{0, 0, 0} C)
    (b : (twistedSqzDGA F_C d hd_sq hd_mem hd_leib).A)
    (t : (twistExtMod hC_m hC_d hC_i F_C
      (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M).M) :
    indSqzOmega hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M
      ((twistExtMod hC_m hC_d hC_i F_C
        (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M).rmodule.toSMul.smul (op b) t) =
      op b.fst • indSqzOmega hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M t := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  letI : Module B.Aᵐᵒᵖ (twistExtMod hC_m hC_d hC_i F_C incl M).M :=
    (twistExtMod hC_m hC_d hC_i F_C incl M).rmodule
  letI : ∀ i, Module B.Aᵐᵒᵖ (teCell hC_m hC_d F_C incl M i).M :=
    fun i ↦ (teCell hC_m hC_d F_C incl M i).rmodule
  letI : ∀ i, Module B.Aᵐᵒᵖ ((idemRightProj B (incl.toAlgebraHom (idemC (F_C.vR i)))
    (incl.map_grading 0 _ (hC_m _)) ((incl.map_d _).symm.trans (by rw [hC_d, map_zero]))).shift (-F_C.K.deg i)).M :=
    fun i ↦ ((idemRightProj B (incl.toAlgebraHom (idemC (F_C.vR i)))
      (incl.map_grading 0 _ (hC_m _)) ((incl.map_d _).symm.trans (by rw [hC_d, map_zero]))).shift (-F_C.K.deg i)).rmodule
  change indSqzOmega hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M (op b • t) = _
  induction t using te_induction hC_m hC_d hC_i F_C incl M with
  | h0 => simp [smul_zero]
  | hadd _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
  | hsingle i m y =>
    have hsm : op b • teSingle hC_m hC_d hC_i F_C incl M i m y =
        teSingle hC_m hC_d hC_i F_C incl M i m (op b • y) := by
      funext j
      change op b • Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C incl M k).M) i (m ⊗ₜ[R] y) j =
        Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C incl M k).M) i (m ⊗ₜ[R] (op b • y)) j
      by_cases h : j = i
      · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
        exact extG_op_smul_tmul (idemCorner M (idemC (F_C.vL j)) (hC_m _) (hC_d _)) _ b m y
      · simp [Pi.single_eq_of_ne h]
    rw [hsm, indSqzOmega_single, indSqzOmega_single, ← mul_smul, ← op_mul, mul_assoc]
    rfl

lemma indSqzOmega_mem (M : DifferentialGradedModule.{0, 0, 0} C) {k : ℤ} {t}
    (ht : t ∈ (twistExtMod hC_m hC_d hC_i F_C
      (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M).grading k) :
    indSqzOmega hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M t ∈ M.grading (k + 1) := by
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hti : t i ∈ dgExtGrading _ _ k := ht i
  refine Submodule.span_induction (p := fun z _ ↦ indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd
      hd_sq hd_mem hd_leib M i z ∈ M.grading (k + 1)) ?_ (by simp)
    (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
    (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hti
  rintro _ ⟨a, b, m, y, hm, hy, hab, rfl⟩
  change op (F_C.ω i * y.1.fst) • fdParity M m.1 ∈ M.grading (k + 1)
  have hyf : y.1.fst ∈ C.grading (b + -F_C.K.deg i) := hy.1
  exact M.mem_grading_congr (by omega)
    (M.smul_mem a _ _ _ (fdParity_mem M hm) (SetLike.mul_mem_graded (F_C.ω_mem i) hyf))

include hsq in
lemma indSqzOmega_d (M : DifferentialGradedModule.{0, 0, 0} C) (t) :
    M.d (indSqzOmega hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M t) +
      indSqzOmega hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M
        ((twistExtMod hC_m hC_d hC_i F_C
          (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M).d t) = 0 := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let Ω := indSqzOmega hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M
  change M.d (Ω t) + Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d t) = 0
  induction t using te_induction hC_m hC_d hC_i F_C incl M with
  | h0 => simp
  | hadd x₁ x₂ h1 h2 =>
    simp only [map_add]
    have h1' : M.d (Ω x₁) + Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d x₁) = 0 := h1
    have h2' : M.d (Ω x₂) + Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d x₂) = 0 := h2
    calc _ = (M.d (Ω x₁) + Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d x₁)) +
          (M.d (Ω x₂) + Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d x₂)) := by abel
      _ = 0 := by rw [h1', h2', add_zero]
  | hsingle i m y =>
  induction m using DirectSum.Decomposition.inductionOn (idemCorner M _ _ _).grading with
  | zero => simp [teSingle]
  | add m₁ m₂ h1 h2 =>
    have : teSingle hC_m hC_d hC_i F_C incl M i (m₁ + m₂) y =
        teSingle hC_m hC_d hC_i F_C incl M i m₁ y + teSingle hC_m hC_d hC_i F_C incl M i m₂ y := by
      dsimp only [teSingle]; rw [TensorProduct.add_tmul, Pi.single_add]
    rw [this]; simp only [map_add]
    calc _ = (M.d (Ω (teSingle hC_m hC_d hC_i F_C incl M i m₁ y)) +
            Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d (teSingle hC_m hC_d hC_i F_C incl M i m₁ y))) +
          (M.d (Ω (teSingle hC_m hC_d hC_i F_C incl M i m₂ y)) +
            Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d (teSingle hC_m hC_d hC_i F_C incl M i m₂ y))) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  | @homogeneous p m =>
  induction y using DirectSum.Decomposition.inductionOn
      ((idemRightProj B (incl.toAlgebraHom (idemC (F_C.vR i))) _ _).shift (-F_C.K.deg i)).grading with
  | zero => simp [teSingle]
  | add y₁ y₂ h1 h2 =>
    have : teSingle hC_m hC_d hC_i F_C incl M i m.1 (y₁ + y₂) =
        teSingle hC_m hC_d hC_i F_C incl M i m.1 y₁ + teSingle hC_m hC_d hC_i F_C incl M i m.1 y₂ := by
      dsimp only [teSingle]; rw [TensorProduct.tmul_add, Pi.single_add]
    rw [this]; simp only [map_add]
    calc _ = (M.d (Ω (teSingle hC_m hC_d hC_i F_C incl M i m.1 y₁)) +
            Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d (teSingle hC_m hC_d hC_i F_C incl M i m.1 y₁))) +
          (M.d (Ω (teSingle hC_m hC_d hC_i F_C incl M i m.1 y₂)) +
            Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d (teSingle hC_m hC_d hC_i F_C incl M i m.1 y₂))) := by abel
      _ = 0 := by rw [h1, h2, add_zero]
  | @homogeneous q y =>
    have hys0 : y.1.1.snd = 0 := sqz_proj_snd_eq_zero hC_m F_C hsq i y.1.2
    have hdy_fst : (d y.1.1).fst = C.d y.1.1.fst := by rw [sqz_d_of_snd_zero F_C d hd_fst hd_snd hys0]
    have hm : m.1.1 ∈ M.grading p := m.2
    have hyf : y.1.1.fst ∈ C.grading (q + -F_C.K.deg i) := y.2.1
    have hT1 : M.d (Ω (teSingle hC_m hC_d hC_i F_C incl M i m.1 y.1)) =
        (p.negOnePow : ℤ) • op (F_C.ω i * y.1.1.fst) • M.d m.1.1 +
        op (C.d (F_C.ω i) * y.1.1.fst) • m.1.1 -
        ((F_C.K.deg i).negOnePow : ℤ) • op (F_C.ω i * C.d y.1.1.fst) • m.1.1 := by
      rw [indSqzOmega_single, fdParity_of_mem M hm, smul_comm (op _), map_zsmul,
        M.leibniz p _ m.1.1 _ hm (SetLike.mul_mem_graded (F_C.ω_mem i) hyf),
        C.leibniz _ _ _ _ (F_C.ω_mem i) hyf]
      simp only [MulOpposite.op_add, add_smul, MulOpposite.op_neg, neg_smul,
        show ∀ (c : ℤ) (a : C.A), op (c • a) = c • op a from fun _ _ ↦ rfl, smul_assoc,
        smul_add, smul_smul, fte_negOnePow_sq, one_smul, fte_negOnePow_succ,
        sub_eq_add_neg, add_assoc]
    have hdel : ∀ j (u : (Env.E C).A),
        indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M j
          (teDelta hC_m hC_d hC_i F_C incl M j i u (m.1 ⊗ₜ[R] y.1)) =
        op (envAct C (F_C.K.deg j + 1) (F_C.ω j) u * y.1.1.fst) • m.1.1 := fun j u ↦ by
      induction u using Env.induction_pt C with
      | h0 => simp [teDelta, MulOpposite.op_zero]
      | hadd _ _ h1 h2 =>
        simp only [teDelta, map_add, LinearMap.add_comp, LinearMap.add_apply, add_mul,
          MulOpposite.op_add, add_smul] at *
        rw [h1, h2]
      | hpt a _ r s hr _ =>
        change indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M j
          (teDelta0 hC_m hC_d hC_i F_C incl M j i (Env.pt C r s)
            (fdParity _ m.1 ⊗ₜ[R] y.1)) = _
        rw [fdParity_of_mem _ m.2, ← TensorProduct.smul_tmul', map_zsmul, map_zsmul,
          teDelta0_pt, envAct_pt_of_mem C _ _ hr s, smul_mul_assoc]
        change (p.negOnePow : ℤ) • op (F_C.ω j * (idemC (F_C.vR j) * s * y.1.1.fst)) •
            fdParity M (op (Env.tw C (F_C.K.deg j) r * idemC (F_C.vL j)) • m.1.1) = _
        have hrm : op (r * idemC (F_C.vL j)) • m.1.1 ∈ M.grading (p + a) :=
          M.mem_grading_congr (by omega) (M.smul_mem p (a + 0) _ _ hm (SetLike.mul_mem_graded hr (hC_m _)))
        rw [Env.tw_of_mem C _ hr, smul_mul_assoc,
          show op (((a * F_C.K.deg j).negOnePow : ℤ) • (r * idemC (F_C.vL j))) =
            ((a * F_C.K.deg j).negOnePow : ℤ) • op (r * idemC (F_C.vL j)) from rfl,
          smul_assoc, map_zsmul, fdParity_of_mem M hrm, smul_comm (op (F_C.ω j * _)),
          smul_comm (op (F_C.ω j * _)), ← mul_smul (op (F_C.ω j * _)), ← op_mul,
          show op (((a * (F_C.K.deg j + 1)).negOnePow : ℤ) • (r * F_C.ω j * s * y.1.1.fst)) =
            ((a * (F_C.K.deg j + 1)).negOnePow : ℤ) • op (r * F_C.ω j * s * y.1.1.fst) from rfl,
          smul_assoc, smul_smul, smul_smul, ← fte_negOnePow_add, ← fte_negOnePow_add]
        refine congrArg₂ (· • ·) (env_negOnePow_val_eq ⟨p, by ring⟩) (congrArg (fun x ↦ op x • m.1.1) ?_)
        calc r * idemC (F_C.vL j) * (F_C.ω j * (idemC (F_C.vR j) * s * y.1.1.fst))
            = r * (idemC (F_C.vL j) * F_C.ω j) * idemC (F_C.vR j) * s * y.1.1.fst := by
                simp only [mul_assoc]
          _ = r * (F_C.ω j * idemC (F_C.vR j)) * s * y.1.1.fst := by
                rw [F_C.ω_left]; simp only [mul_assoc]
          _ = r * F_C.ω j * s * y.1.1.fst := by rw [F_C.ω_right]
    have hT2 : Ω ((twistExtMod hC_m hC_d hC_i F_C incl M).d
          (teSingle hC_m hC_d hC_i F_C incl M i m.1 y.1)) =
        -((p.negOnePow : ℤ) • op (F_C.ω i * y.1.1.fst) • M.d m.1.1) +
        ((F_C.K.deg i).negOnePow : ℤ) • op (F_C.ω i * C.d y.1.1.fst) • m.1.1 +
        ∑ j, op (envAct C (F_C.K.deg j + 1) (F_C.ω j) (F_C.K.δ j i) * y.1.1.fst) • m.1.1 := by
      change ∑ j, indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M j
        ((teCell hC_m hC_d F_C incl M j).d
          (Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C incl M k).M) i (m.1 ⊗ₜ[R] y.1) j) +
         ∑ l, teDelta hC_m hC_d hC_i F_C incl M j l (F_C.K.δ j l)
          (Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C incl M k).M) i (m.1 ⊗ₜ[R] y.1) l)) = _
      simp only [map_add, map_sum, Finset.sum_add_distrib]
      have hA : (∑ j, indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M j
          ((teCell hC_m hC_d F_C incl M j).d
            (Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C incl M k).M) i (m.1 ⊗ₜ[R] y.1) j))) =
          -((p.negOnePow : ℤ) • op (F_C.ω i * y.1.1.fst) • M.d m.1.1) +
          ((F_C.K.deg i).negOnePow : ℤ) • op (F_C.ω i * C.d y.1.1.fst) • m.1.1 := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, show (teCell hC_m hC_d F_C incl M i).d (m.1 ⊗ₜ[R] y.1) = _ from
            extG_d_tmul _ _ m.2 y.1, map_add, map_zsmul]
          change op (F_C.ω i * y.1.1.fst) • fdParity M (M.d m.1.1) +
            (p.negOnePow : ℤ) • op (F_C.ω i * ((-F_C.K.deg i).negOnePow : ℤ) • (d y.1.1).fst) •
              fdParity M m.1.1 = _
          rw [fdParity_of_mem M (M.d_mem p _ hm), fdParity_of_mem M hm, hdy_fst, fte_negOnePow_neg,
            mul_smul_comm,
            show op (((F_C.K.deg i).negOnePow : ℤ) • (F_C.ω i * C.d y.1.1.fst)) =
              ((F_C.K.deg i).negOnePow : ℤ) • op (F_C.ω i * C.d y.1.1.fst) from rfl,
            smul_assoc, smul_comm (op (F_C.ω i * C.d y.1.1.fst)), smul_comm (op (F_C.ω i * y.1.1.fst)),
            fte_negOnePow_succ, neg_smul, smul_smul, smul_smul, ← fte_negOnePow_add]
          have hps' : ((p + F_C.K.deg i).negOnePow : ℤ) * (p.negOnePow : ℤ) = (F_C.K.deg i).negOnePow := by
            rw [← fte_negOnePow_add]; exact env_negOnePow_val_eq ⟨p, by ring⟩
          rw [hps']
        · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero, map_zero]
        · simp
      have hB : (∑ j, ∑ l, indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M j
          (teDelta hC_m hC_d hC_i F_C incl M j l (F_C.K.δ j l)
            (Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C incl M k).M) i (m.1 ⊗ₜ[R] y.1) l))) =
          ∑ j, op (envAct C (F_C.K.deg j + 1) (F_C.ω j) (F_C.K.δ j i) * y.1.1.fst) • m.1.1 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, hdel j]
        · intro l _ hli; rw [Pi.single_eq_of_ne hli, map_zero, map_zero]
        · simp
      rw [hA, hB]
    have hsum : ∑ j, op (envAct C (F_C.K.deg j + 1) (F_C.ω j) (F_C.K.δ j i) * y.1.1.fst) • m.1.1 =
        op ((∑ j, envAct C (F_C.K.deg j + 1) (F_C.ω j) (F_C.K.δ j i)) * y.1.1.fst) • m.1.1 := by
      rw [Finset.sum_mul]
      change _ = MulOpposite.opAddEquiv (∑ j, _) • m.1.1
      rw [map_sum, Finset.sum_smul]; rfl
    rw [hT1, hT2, hsum]
    have hω : op (C.d (F_C.ω i) * y.1.1.fst) • m.1.1 +
        op ((∑ j, envAct C (F_C.K.deg j + 1) (F_C.ω j) (F_C.K.δ j i)) * y.1.1.fst) • m.1.1 = 0 := by
      rw [← add_smul, ← MulOpposite.op_add, ← add_mul, F_C.ω_d i, zero_mul,
        MulOpposite.op_zero, zero_smul]
    calc _ = op (C.d (F_C.ω i) * y.1.1.fst) • m.1.1 +
          op ((∑ j, envAct C (F_C.K.deg j + 1) (F_C.ω j) (F_C.K.δ j i)) * y.1.1.fst) • m.1.1 := by abel
      _ = 0 := hω

include hC_m hC_d hC_i hsq hd_fst hd_snd in
/-- Quotient-free induced module `M ⊗_C B = M × (M ⊗_C K_C ⊗_C B)` over `twistedSqzDGA`. -/
def indSqzMod (M : DifferentialGradedModule.{0, 0, 0} C) :
    DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib) :=
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let KB := twistExtMod hC_m hC_d hC_i F_C incl M
  letI instKBM : Module B.Aᵐᵒᵖ KB.M := KB.rmodule
  letI instKBM' : ∀ i, Module B.Aᵐᵒᵖ (teCell hC_m hC_d F_C incl M i).M := fun i ↦ (teCell _ _ _ _ _ i).rmodule
  let Ω := indSqzOmega hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M
  let act : M.M → (bimOf (TwistCol.module F_C.K)).rightModule.M → KB.M :=
    fun m k i ↦ teActElem hC_m hC_d hC_i F_C incl M i (TwistCol.ent F_C.K k i) m
  have hact_zero_m : ∀ k, act 0 k = 0 := fun k ↦ funext fun i ↦ map_zero _
  have hact_zero_k : ∀ m, act m 0 = 0 := fun m ↦ funext fun i ↦ by
    change teActElem _ _ _ _ _ _ i 0 m = 0; simp
  have hact_add_m : ∀ m₁ m₂ k, act (m₁ + m₂) k = act m₁ k + act m₂ k :=
    fun m₁ m₂ k ↦ funext fun i ↦ map_add _ _ _
  have hact_add_k : ∀ m k₁ k₂, act m (k₁ + k₂) = act m k₁ + act m k₂ := fun m k₁ k₂ ↦ funext fun i ↦ by
    change teActElem _ _ _ _ _ _ i (TwistCol.ent F_C.K k₁ i + TwistCol.ent F_C.K k₂ i) m = _
    rw [map_add, LinearMap.add_apply]; rfl
  have hact_smul_k : ∀ (r : R) m k, act m (r • k) = r • act m k := fun r m k ↦ funext fun i ↦ by
    change teActElem _ _ _ _ _ _ i (r • TwistCol.ent F_C.K k i) m = r • _
    rw [map_smul, LinearMap.smul_apply]
  have hkb_zero_snd : ∀ (k : (bimOf (TwistCol.module F_C.K)).rightModule.M) (t : KB.M),
      op (⟨0, k⟩ : B.A) • t = 0 := fun k t ↦ by
    induction t using te_induction hC_m hC_d hC_i F_C incl M with
    | h0 => simp
    | hadd _ _ h1 h2 => rw [smul_add, h1, h2, add_zero]
    | hsingle i m y =>
      funext j
      change op (⟨0, k⟩ : B.A) •
        Pi.single (M := fun l ↦ (teCell hC_m hC_d F_C incl M l).M) i (m ⊗ₜ[R] y) j = 0
      by_cases h : j = i
      · subst h
        let Yj := (idemRightProj B (incl.toAlgebraHom (idemC (F_C.vR j)))
          (incl.map_grading 0 _ (hC_m _)) ((incl.map_d _).symm.trans (by rw [hC_d, map_zero]))).shift (-F_C.K.deg j)
        letI : Module B.Aᵐᵒᵖ Yj.M := Yj.rmodule
        rw [Pi.single_eq_same]
        refine (extG_op_smul_tmul (idemCorner M (idemC (F_C.vL j)) (hC_m _) (hC_d _))
          Yj (⟨0, k⟩ : B.A) m y).trans ?_
        have hy0 : op (⟨0, k⟩ : B.A) • (y : Yj.M) = 0 := Subtype.ext (sqz_proj_mul_snd hC_m F_C hsq j y.2 k)
        rw [hy0, TensorProduct.tmul_zero]
      · simp [Pi.single_eq_of_ne h]
  have hact_mul_r : ∀ m k (c : C.A),
      act m (op c • k) = op (⟨c, 0⟩ : B.A) • act m k := fun m k c ↦ funext fun i ↦ by
    have hent : TwistCol.ent F_C.K (op c • k) i = TwistCol.ent F_C.K k i * Env.pt C 1 c := by
      have h := bimOf_rightMul (TwistCol.module F_C.K) c k
      exact (congrArg (fun z ↦ TwistCol.ent F_C.K z i) h).trans rfl
    change teActElem _ _ _ _ _ _ i (TwistCol.ent F_C.K (op c • k) i) m = op (incl.toAlgebraHom c) • _
    rw [hent, teActElem_smul_right]
  have hact_mul_l : ∀ m (c : C.A) k,
      act m (SquareZeroExtCarrier.leftAct c k) = act (op c • m) k := fun m c k ↦ by
    induction c using DirectSum.Decomposition.inductionOn C.grading with
    | zero => rw [SquareZeroExtCarrier.leftAct_zero_left, hact_zero_k, MulOpposite.op_zero,
        zero_smul, hact_zero_m]
    | add _ _ h1 h2 =>
      rw [SquareZeroExtCarrier.leftAct_add_left, hact_add_k, h1, h2, MulOpposite.op_add,
        add_smul, hact_add_m]
    | @homogeneous p c =>
    induction k using DirectSum.Decomposition.inductionOn
        (bimOf (TwistCol.module F_C.K)).rightModule.grading with
    | zero => rw [SquareZeroExtCarrier.leftAct_zero_right, hact_zero_k, hact_zero_k]
    | add _ _ h1 h2 =>
      rw [SquareZeroExtCarrier.leftAct_add_right, hact_add_k, h1, h2, hact_add_k]
    | @homogeneous q k =>
      funext i
      have hla := bimOf_leftAction (TwistCol.module F_C.K) c k.2
      have hent : TwistCol.ent F_C.K (SquareZeroExtCarrier.leftAct c.1 k.1) i =
          ((p * q).negOnePow : ℤ) • (TwistCol.ent F_C.K k.1 i * Env.pt C c.1 1) := by
        change TwistCol.ent F_C.K (leftActionTotal C C _ _ c.1 k.1) i = _
        rw [hla, TwistCol.ent_zsmul, Pi.smul_apply, TwistCol.ent_smul]; rfl
      have hkm : TwistCol.ent F_C.K k.1 i ∈ (Env.E C).grading (q - F_C.K.deg i) := k.2 i
      change teActElem _ _ _ _ _ _ i (TwistCol.ent F_C.K (SquareZeroExtCarrier.leftAct c.1 k.1) i) m = _
      rw [hent, map_zsmul, LinearMap.smul_apply, teActElem_smul_left hC_m hC_d hC_i F_C incl M i c.2 hkm m,
        sub_add_cancel, smul_smul, fte_negOnePow_sq, one_smul]
  letI instSMul : SMul B.Aᵐᵒᵖ (M.M × KB.M) :=
    ⟨fun b x ↦ (op b.unop.fst • x.1, act x.1 b.unop.snd + b • x.2)⟩
  letI instMod : Module B.Aᵐᵒᵖ (M.M × KB.M) :=
    { one_smul := fun ⟨m, t⟩ ↦ Prod.ext (by change op (1 : C.A) • m = m; rw [op_one, one_smul])
        (by change act m 0 + (1 : B.Aᵐᵒᵖ) • t = t; rw [hact_zero_k, zero_add, one_smul])
      mul_smul := fun ⟨b₂⟩ ⟨b₁⟩ ⟨m, t⟩ ↦ Prod.ext
        (by change op (b₁.fst * b₂.fst) • m = op b₂.fst • op b₁.fst • m; rw [op_mul, mul_smul])
        (by
          have hb₂ : b₂ = ⟨b₂.fst, 0⟩ + ⟨0, b₂.snd⟩ :=
            SquareZeroExtCarrier.ext (add_zero _).symm (zero_add _).symm
          change act m (SquareZeroExtCarrier.leftAct b₁.fst b₂.snd + op b₂.fst • b₁.snd) +
              (op b₂ * op b₁) • t =
            act (op b₁.fst • m) b₂.snd + op b₂ • (act m b₁.snd + op b₁ • t)
          rw [hact_add_k, hact_mul_l, hact_mul_r, smul_add, mul_smul]
          have h0 : op b₂ • act m b₁.snd = op (⟨b₂.fst, 0⟩ : B.A) • act m b₁.snd := by
            conv_lhs => rw [hb₂]
            rw [MulOpposite.op_add, add_smul, hkb_zero_snd, add_zero]
          rw [h0]; abel)
      smul_zero := fun ⟨b⟩ ↦ Prod.ext (smul_zero _)
        (by change act 0 b.snd + op b • (0 : KB.M) = 0; rw [hact_zero_m, smul_zero, add_zero])
      smul_add := fun ⟨b⟩ ⟨m₁, t₁⟩ ⟨m₂, t₂⟩ ↦ Prod.ext (smul_add _ _ _)
        (by change act (m₁ + m₂) b.snd + op b • (t₁ + t₂) =
              (act m₁ b.snd + op b • t₁) + (act m₂ b.snd + op b • t₂)
            rw [hact_add_m, smul_add]; abel)
      add_smul := fun ⟨b₁⟩ ⟨b₂⟩ ⟨m, t⟩ ↦ Prod.ext
        (by change op (b₁.fst + b₂.fst) • m = op b₁.fst • m + op b₂.fst • m
            rw [MulOpposite.op_add, add_smul])
        (by change act m (b₁.snd + b₂.snd) + (op b₁ + op b₂) • t =
              (act m b₁.snd + op b₁ • t) + (act m b₂.snd + op b₂ • t)
            rw [hact_add_k, add_smul]; abel)
      zero_smul := fun ⟨m, t⟩ ↦ Prod.ext
        (by change op (0 : C.A) • m = 0; rw [MulOpposite.op_zero, zero_smul])
        (by change act m 0 + (0 : B.Aᵐᵒᵖ) • t = 0; rw [hact_zero_k, zero_smul, add_zero]) }
  letI instTowerKB : IsScalarTower R B.Aᵐᵒᵖ KB.M := KB.isScalarTower
  letI instTower : IsScalarTower R B.Aᵐᵒᵖ (M.M × KB.M) :=
    ⟨fun r ⟨b⟩ ⟨m, t⟩ ↦ Prod.ext
      (by change op (r • b.fst) • m = r • (op b.fst • m); rw [op_smul, smul_assoc])
      (by change act m (r • b.snd) + (r • op b) • t = r • (act m b.snd + op b • t)
          rw [hact_smul_k, smul_assoc, smul_add])⟩
  have hint := prodDGGrading_isInternal M.grading KB.grading
  letI := hint.chooseDecomposition
  have hΩ_act : ∀ k t, act (Ω t) k = 0 := fun k t ↦ funext fun j ↦ by
    change teActElem _ _ _ _ _ _ j (TwistCol.ent F_C.K k j) (Ω t) = 0
    rw [← TwistCol.f_ent F_C.K k j]
    induction t using te_induction hC_m hC_d hC_i F_C incl M with
    | h0 => simp [Ω]
    | hadd _ _ h1 h2 => simp only [Ω, map_add] at *; rw [h1, h2, add_zero]
    | hsingle l m' y' =>
      change teActElem _ _ _ _ _ _ j (F_C.K.f j * TwistCol.ent F_C.K k j)
        (indSqzOmega _ _ _ _ _ _ _ _ _ _ M _) = 0
      rw [indSqzOmega_single]
      exact sqz_teActElem_omega_zero hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
        l j y'.1.fst _ _
  { M := M.M × KB.M
    grading := fun k ↦ (M.grading k).prod (KB.grading k)
    smul_mem := fun p q ⟨m, t⟩ b ⟨hm, ht⟩ ⟨hbc, hbk⟩ ↦
      ⟨M.smul_mem p q m b.fst hm hbc,
       add_mem (fun i ↦ (show p + (q - F_C.K.deg i) + F_C.K.deg i = p + q by omega) ▸
          teActElem_mem hC_m hC_d hC_i F_C incl M i (hbk i) hm)
        (KB.smul_mem p q t b ht ⟨hbc, hbk⟩)⟩
    d := { toFun := fun ⟨m, t⟩ ↦ (M.d m + Ω t, KB.d t)
           map_add' := fun ⟨m₁, t₁⟩ ⟨m₂, t₂⟩ ↦ Prod.ext
             (by change M.d (m₁ + m₂) + Ω (t₁ + t₂) = (M.d m₁ + Ω t₁) + (M.d m₂ + Ω t₂)
                 rw [map_add, map_add]; abel)
             (map_add KB.d t₁ t₂)
           map_smul' := fun r ⟨m, t⟩ ↦ Prod.ext
             (by change M.d (r • m) + Ω (r • t) = r • (M.d m + Ω t)
                 rw [map_smul, map_smul, smul_add])
             (map_smul KB.d r t) }
    d_comp_d := LinearMap.ext fun ⟨m, t⟩ ↦ Prod.ext
      (by change M.d (M.d m + Ω t) + Ω (KB.d t) = 0
          rw [map_add, show M.d (M.d m) = 0 from LinearMap.congr_fun M.d_comp_d m, zero_add]
          exact indSqzOmega_d hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M t)
      (LinearMap.congr_fun KB.d_comp_d t)
    d_mem := fun k ⟨m, t⟩ ⟨hm, ht⟩ ↦
      ⟨add_mem (M.d_mem k m hm)
        (indSqzOmega_mem hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M ht),
       KB.d_mem k t ht⟩
    leibniz := fun p q ⟨m, t⟩ b ⟨hm, ht⟩ ⟨hbc, hbk⟩ ↦ Prod.ext
      (by
        change M.d (op b.fst • m) + Ω (act m b.snd + op b • t) =
          op b.fst • (M.d m + Ω t) + (p.negOnePow : ℤ) • op (d b).fst • m
        rw [M.leibniz p q m b.fst hm hbc, map_add,
          show Ω (op b • t) = op b.fst • Ω t from
            indSqzOmega_smul hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M b t,
          hd_fst b, MulOpposite.op_add, add_smul, smul_add, smul_add]
        have hactΩ : Ω (act m b.snd) = (p.negOnePow : ℤ) •
            op (∑ i, envAct C (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K b.snd i)) • m := by
          change ∑ i, indSqzOmegaCell hC_m hC_d F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M i
            (teActElem hC_m hC_d hC_i F_C incl M i _ m) = _
          rw [Finset.sum_congr rfl fun i _ ↦
            indSqzOmegaCell_teActElem hC_m hC_d hC_i F_C d hd_fst hd_snd hd_sq hd_mem hd_leib M i _ hm,
            ← Finset.smul_sum]
          congr 1
          change _ = MulOpposite.opAddEquiv (∑ i, _) • m
          rw [map_sum, Finset.sum_smul]; rfl
        rw [hactΩ]; abel)
      (by
        dsimp only
        change KB.d (act m b.snd + op b • t) =
          (act (M.d m + Ω t) b.snd + op b • KB.d t) +
          (p.negOnePow : ℤ) • (act m (d b).snd + op (d b) • t)
        rw [map_add, KB.leibniz p q t b ht ⟨hbc, hbk⟩, hact_add_m, hΩ_act, add_zero, smul_add]
        have hact_d : KB.d (act m b.snd) =
            act (M.d m) b.snd + (p.negOnePow : ℤ) • act m (d b).snd := funext fun j ↦ by
          change (teCell hC_m hC_d F_C incl M j).d
              (teActElem hC_m hC_d hC_i F_C incl M j (TwistCol.ent F_C.K b.snd j) m) +
            ∑ i, teDelta hC_m hC_d hC_i F_C incl M j i (F_C.K.δ j i)
              (teActElem hC_m hC_d hC_i F_C incl M i (TwistCol.ent F_C.K b.snd i) m) =
            teActElem hC_m hC_d hC_i F_C incl M j (TwistCol.ent F_C.K b.snd j) (M.d m) +
            (p.negOnePow : ℤ) • teActElem hC_m hC_d hC_i F_C incl M j
              (TwistCol.ent F_C.K (d b).snd j) m
          rw [teActElem_d hC_m hC_d hC_i F_C incl M j hm, hd_snd b]
          have hsum : ∑ i, teDelta hC_m hC_d hC_i F_C incl M j i (F_C.K.δ j i)
                (teActElem hC_m hC_d hC_i F_C incl M i (TwistCol.ent F_C.K b.snd i) m) =
              (p.negOnePow : ℤ) • teActElem hC_m hC_d hC_i F_C incl M j
                (∑ i, F_C.K.δ j i * TwistCol.ent F_C.K b.snd i) m := by
            rw [map_sum, LinearMap.sum_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [teActElem_mul_delta hC_m hC_d hC_i F_C incl M j i (F_C.K.δ_mem j i) _ hm,
              TwistCol.f_ent]
          rw [hsum, show TwistCol.ent F_C.K ((bimOf (TwistCol.module F_C.K)).rightModule.d b.snd) j =
            ∑ i, F_C.K.δ j i * TwistCol.ent F_C.K b.snd i +
              ((F_C.K.deg j).negOnePow : ℤ) • (Env.E C).d (TwistCol.ent F_C.K b.snd j) from rfl,
            map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul,
            ← fte_negOnePow_add]
          abel
        rw [hact_d]; abel) }

/-- Canonical unit `M ⟶ restrictScalars incl (indSqzMod M)`. -/
def indSqzUnit (M : DifferentialGradedModule.{0, 0, 0} C) :
    M ⟶ restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)
      (indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M) where
  toFun := LinearMap.inl R M.M _
  map_smul m c := Prod.ext rfl (by
    let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
    let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
    let KB := twistExtMod hC_m hC_d hC_i F_C incl M
    letI : Module B.Aᵐᵒᵖ KB.M := KB.rmodule
    let a : KB.M := fun i ↦ teActElem hC_m hC_d hC_i F_C incl M i
        (TwistCol.ent F_C.K (0 : (bimOf (TwistCol.module F_C.K)).rightModule.M) i) m
    have h0 : a = 0 := funext fun i ↦ by change teActElem _ _ _ _ _ _ i 0 m = 0; simp
    change (0 : KB.M) = a + op (⟨c, 0⟩ : B.A) • (0 : KB.M)
    rw [h0, smul_zero, add_zero])
  map_grading _ _ hm := ⟨hm, Submodule.zero_mem _⟩
  map_d := LinearMap.ext fun m ↦ Prod.ext
    (by change M.d m = M.d m + indSqzOmega _ _ _ _ _ _ _ _ _ _ M 0; rw [map_zero, add_zero])
    (by change 0 = (twistExtMod _ _ _ _ _ M).d 0; rw [map_zero])

lemma indSqzMod_zero_single (M : DifferentialGradedModule.{0, 0, 0} C) (i : ι) (m y) :
    let IM := indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
    ((0, teSingle hC_m hC_d hC_i F_C
      (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i m y) : IM.M) =
      IM.rmodule.toSMul.smul (op ((⟨0, TwistCol.gen F_C.K i⟩ :
        (twistedSqzDGA F_C d hd_sq hd_mem hd_leib).A) * y.1)) (m.1, 0) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let IM := indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
  let KB := twistExtMod hC_m hC_d hC_i F_C incl M
  letI : Module B.Aᵐᵒᵖ IM.M := IM.rmodule
  letI : Module B.Aᵐᵒᵖ (M.M × KB.M) := IM.rmodule
  letI : Module B.Aᵐᵒᵖ KB.M := KB.rmodule
  letI : ∀ j, Module B.Aᵐᵒᵖ (teCell hC_m hC_d F_C incl M j).M := fun j ↦ (teCell _ _ _ _ _ j).rmodule
  change ((0, teSingle hC_m hC_d hC_i F_C incl M i m y) : IM.M) =
    op ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * y.1) • ((m.1, 0) : IM.M)
  rw [op_mul, mul_smul]
  have h1 : op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) •
      ((m.1, 0) : (indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M).M) =
      (0, teSingle hC_m hC_d hC_i F_C incl M i m
        ⟨incl.toAlgebraHom (idemC (F_C.vR i)), by
          change _ * _ = _; rw [← map_mul, hC_i]⟩) := by
    apply Prod.ext (by change op (0 : C.A) • m.1 = 0; rw [MulOpposite.op_zero, zero_smul])
    funext j
    change teActElem hC_m hC_d hC_i F_C incl M j (TwistCol.ent F_C.K (TwistCol.gen F_C.K i) j) m.1 +
        (op _ • (0 : (twistExtMod hC_m hC_d hC_i F_C incl M).M)) j =
      Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C incl M k).M) i (m ⊗ₜ[R] _) j
    rw [smul_zero, Pi.zero_apply, add_zero, TwistCol.ent_gen]
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, F_C.f_eq, teActElem_pt]
      congr 1
      · apply Subtype.ext
        change op (Env.tw C (F_C.K.deg j) (idemC (F_C.vL j)) * idemC (F_C.vL j)) • m.1 = m.1
        rw [Env.tw_of_mem C _ (hC_m _), zero_mul, Int.negOnePow_zero, Units.val_one, one_zsmul,
          hC_i, m.2]
      · apply Subtype.ext
        exact congrArg incl.toAlgebraHom (hC_i (F_C.vR j))
    · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h]; simp
  rw [h1]
  apply Prod.ext (by change (0 : M.M) = op y.1.fst • (0 : M.M); rw [smul_zero])
  funext j
  change Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C incl M k).M) i (m ⊗ₜ[R] y) j =
    teActElem hC_m hC_d hC_i F_C incl M j _ 0 +
      op y.1 • Pi.single (M := fun k ↦ (teCell hC_m hC_d F_C incl M k).M) i (m ⊗ₜ[R] _) j
  rw [map_zero, zero_add]
  by_cases h : j = i
  · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
    let Yj := (idemRightProj B (incl.toAlgebraHom (idemC (F_C.vR j)))
      (incl.map_grading 0 _ (hC_m _)) ((incl.map_d _).symm.trans (by rw [hC_d, map_zero]))).shift (-F_C.K.deg j)
    letI : Module B.Aᵐᵒᵖ Yj.M := Yj.rmodule
    refine Eq.symm ((extG_op_smul_tmul (idemCorner M (idemC (F_C.vL j)) (hC_m _) (hC_d _)) Yj y.1 m
      ⟨incl.toAlgebraHom (idemC (F_C.vR j)), by change _ * _ = _; rw [← map_mul, hC_i]⟩).trans ?_)
    exact congrArg (m ⊗ₜ[R] ·) (Subtype.ext y.2)
  · simp [Pi.single_eq_of_ne h]

/-- Universal `Bᵐᵒᵖ`-linear lift of a `Cᵐᵒᵖ`-linear map `g : M → N`. -/
def indSqzLiftLin {M : DifferentialGradedModule.{0, 0, 0} C}
    {N : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)}
    (g : M.M →ₗ[R] N.M) :
    (indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M).M →ₗ[R] N.M :=
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  letI : Module B.Aᵐᵒᵖ N.M := N.rmodule
  letI : IsScalarTower R B.Aᵐᵒᵖ N.M := N.isScalarTower
  g.comp (LinearMap.fst R _ _) +
    (teEval hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M
      (fun i ↦
        { toFun := fun m ↦ op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • g m
          map_add' := fun x y ↦ by rw [map_add, smul_add]
          map_smul' := fun r x ↦ by
            change op _ • g (r • x) = r • _
            rw [map_smul, smul_comm] })).comp (LinearMap.snd R _ _)

lemma indSqzLiftLin_zero {M : DifferentialGradedModule.{0, 0, 0} C}
    {N : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)}
    (g : M.M →ₗ[R] N.M) (m : M.M) :
    indSqzLiftLin hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib g (m, 0) = g m := by
  dsimp only [indSqzLiftLin]
  change g m + (teEval hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M _) 0 = g m
  rw [map_zero, add_zero]

lemma indSqzLiftLin_smul {M : DifferentialGradedModule.{0, 0, 0} C}
    {N : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)}
    (g : M.M →ₗ[R] N.M)
    (hg_smul : ∀ (m : M.M) (c : C.A),
      g (op c • m) = N.rmodule.toSMul.smul (op ((⟨c, 0⟩ : (twistedSqzDGA F_C d hd_sq hd_mem hd_leib).A))) (g m))
    (x : (indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M).M)
    (b : (twistedSqzDGA F_C d hd_sq hd_mem hd_leib).A) :
    let IM := indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
    indSqzLiftLin hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib g (IM.rmodule.toSMul.smul (op b) x) =
      N.rmodule.toSMul.smul (op b) (indSqzLiftLin hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib g x) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let KB := twistExtMod hC_m hC_d hC_i F_C incl M
  letI : Module B.Aᵐᵒᵖ N.M := N.rmodule
  letI : IsScalarTower R B.Aᵐᵒᵖ N.M := N.isScalarTower
  letI : Module B.Aᵐᵒᵖ KB.M := KB.rmodule
  have hg_smul' : ∀ (m : M.M) (c : C.A), g (op c • m) = op (⟨c, 0⟩ : B.A) • g m := hg_smul
  let θ : ι → M.M →ₗ[R] N.M := fun i ↦
    { toFun := fun m ↦ op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • g m
      map_add' := fun x y ↦ by rw [map_add, smul_add]
      map_smul' := fun r x ↦ by change op _ • g (r • x) = r • _; rw [map_smul, smul_comm] }
  rcases x with ⟨m, t⟩
  have hcell : ∀ i (u : (Env.E C).A),
      teEvalCell hC_m hC_d F_C incl M θ i (teActElem hC_m hC_d hC_i F_C incl M i u m) =
        op (envActAlong C incl.toAlgebraHom (F_C.K.deg i) (⟨0, TwistCol.gen F_C.K i⟩ : B.A) u) • g m := by
    intro i u
    induction u using Env.induction_pt C with
    | h0 => simp [MulOpposite.op_zero]
    | hadd _ _ h1 h2 => simp only [map_add, LinearMap.add_apply, MulOpposite.op_add, add_smul, h1, h2]
    | hpt a _ r s hr _ =>
      rw [teActElem_pt, envActAlong_pt_of_mem C incl.toAlgebraHom _ _ hr s]
      change op (incl.toAlgebraHom (idemC (F_C.vR i) * s)) •
          op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) •
          g (op (Env.tw C (F_C.K.deg i) r * idemC (F_C.vL i)) • m) = _
      rw [Env.tw_of_mem C _ hr, smul_mul_assoc,
        show op (((a * F_C.K.deg i).negOnePow : ℤ) • (r * idemC (F_C.vL i))) =
          ((a * F_C.K.deg i).negOnePow : ℤ) • op (r * idemC (F_C.vL i)) from rfl,
        smul_assoc, map_zsmul, smul_comm (op (⟨0, TwistCol.gen F_C.K i⟩ : B.A)),
        smul_comm (op (incl.toAlgebraHom _)), hg_smul', ← mul_smul, ← mul_smul, ← op_mul, ← op_mul,
        show op (((a * F_C.K.deg i).negOnePow : ℤ) • _) =
          ((a * F_C.K.deg i).negOnePow : ℤ) • op _ from rfl, smul_assoc]
      refine congrArg (fun z ↦ ((a * F_C.K.deg i).negOnePow : ℤ) • op z • g m) ?_
      change incl.toAlgebraHom (r * idemC (F_C.vL i)) *
          ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * incl.toAlgebraHom (idemC (F_C.vR i) * s)) =
        incl.toAlgebraHom r * (⟨0, TwistCol.gen F_C.K i⟩ : B.A) * incl.toAlgebraHom s
      rw [map_mul, map_mul]
      calc incl.toAlgebraHom r * incl.toAlgebraHom (idemC (F_C.vL i)) *
              ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * (incl.toAlgebraHom (idemC (F_C.vR i)) * incl.toAlgebraHom s))
          = incl.toAlgebraHom r * (incl.toAlgebraHom (idemC (F_C.vL i)) * ⟨0, TwistCol.gen F_C.K i⟩) *
              incl.toAlgebraHom (idemC (F_C.vR i)) * incl.toAlgebraHom s := by simp only [mul_assoc]
        _ = incl.toAlgebraHom r * ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * incl.toAlgebraHom (idemC (F_C.vR i))) *
              incl.toAlgebraHom s := by rw [show incl.toAlgebraHom (idemC (F_C.vL i)) *
                ⟨0, TwistCol.gen F_C.K i⟩ = ⟨0, TwistCol.gen F_C.K i⟩ from sqz_gen_left hC_m hC_i F_C i]
                                        simp only [mul_assoc]
        _ = _ := by rw [show (⟨0, TwistCol.gen F_C.K i⟩ : B.A) * incl.toAlgebraHom (idemC (F_C.vR i)) =
              ⟨0, TwistCol.gen F_C.K i⟩ from sqz_gen_right hC_m hC_i F_C i]
  let a : KB.M := fun i ↦ teActElem hC_m hC_d hC_i F_C incl M i (TwistCol.ent F_C.K b.snd i) m
  have hte : teEval hC_m hC_d hC_i F_C incl M θ a = op (⟨0, b.snd⟩ : B.A) • g m := by
    change ∑ i, teEvalCell hC_m hC_d F_C incl M θ i (teActElem hC_m hC_d hC_i F_C incl M i _ m) = _
    rw [Finset.sum_congr rfl fun i _ ↦ hcell i _, sqz_snd_eq_sum F_C d hd_fst hd_snd hd_sq hd_mem hd_leib b.snd]
    change _ = MulOpposite.opAddEquiv (∑ i, _) • g m
    rw [map_sum, Finset.sum_smul]; rfl
  let tk : KB.M := t
  change g (op b.fst • m) + teEval hC_m hC_d hC_i F_C incl M θ (a + op b • tk) =
    op b • (g m + teEval hC_m hC_d hC_i F_C incl M θ tk)
  have hb : b = ⟨b.fst, 0⟩ + ⟨0, b.snd⟩ := SquareZeroExtCarrier.ext (add_zero _).symm (zero_add _).symm
  rw [map_add, hte, teEval_smul, hg_smul', smul_add, ← add_assoc, ← add_smul, ← MulOpposite.op_add, ← hb]

lemma indSqzLiftLin_mem {M : DifferentialGradedModule.{0, 0, 0} C}
    {N : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)}
    (g : M.M →ₗ[R] N.M) (k : ℤ) (hg_m : ∀ p m, m ∈ M.grading p → g m ∈ N.grading (p + k))
    {p : ℤ} {x} (hx : x ∈ (indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M).grading p) :
    indSqzLiftLin hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib g x ∈ N.grading (p + k) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  refine add_mem (hg_m p x.1 hx.1) (Submodule.sum_mem _ fun i _ ↦ ?_)
  have hti : x.2 i ∈ dgExtGrading _ _ p := hx.2 i
  refine Submodule.span_induction (p := fun z _ ↦ teEvalCell hC_m hC_d F_C incl M _ i z ∈ N.grading (p + k))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
    (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h) hti
  rintro _ ⟨a, b, m, y, hm, hy, hab, rfl⟩
  letI : Module B.Aᵐᵒᵖ N.M := N.rmodule
  change op y.1 • op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • g m.1 ∈ N.grading (p + k)
  have hgm : (⟨0, TwistCol.gen F_C.K i⟩ : B.A) ∈ B.grading (F_C.K.deg i) :=
    ⟨Submodule.zero_mem _, (TwistCol.basis F_C.K).gen_mem i⟩
  exact N.mem_grading_congr (by omega)
    (N.smul_mem _ _ _ y.1 (N.smul_mem _ _ _ _ (hg_m a m.1 hm) hgm) hy)

/-- Universal strict `B`-module lift of `g : M ⟶ restrictScalars incl N`. -/
def indSqzLift {M : DifferentialGradedModule.{0, 0, 0} C}
    {N : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)}
    (g : M ⟶ restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) N) :
    indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M ⟶ N :=
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let IM := indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
  letI : Module B.Aᵐᵒᵖ N.M := N.rmodule
  letI : Module B.Aᵐᵒᵖ IM.M := IM.rmodule
  letI : Module B.Aᵐᵒᵖ (M.M × (twistExtMod hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M).M) := IM.rmodule
  let F := indSqzLiftLin hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib g.toFun
  have hFsm : ∀ x b, F (op b • x) = op b • F x :=
    indSqzLiftLin_smul hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib g.toFun g.map_smul
  have hF0 : ∀ m : M.M, F ((m, 0) : IM.M) = g.toFun m :=
    indSqzLiftLin_zero hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib g.toFun
  have hgd : ∀ m : M.M, g.toFun (M.d m) = N.d (g.toFun m) := fun m ↦ LinearMap.congr_fun g.map_d m
  { toFun := F
    map_smul := hFsm
    map_grading := fun p x hx ↦
      N.mem_grading_congr (by omega)
        (indSqzLiftLin_mem hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
          g.toFun 0 (fun q m hm ↦ N.mem_grading_congr (by omega) (g.map_grading q m hm)) hx)
    map_d := LinearMap.ext fun ⟨m, t⟩ ↦ by
      change F (M.d m + indSqzOmega _ _ _ _ _ _ _ _ _ _ M t, _) = N.d (F ((m, t) : IM.M))
      have hmt : ((m, t) : IM.M) = ((m, 0) : IM.M) + ((0, t) : IM.M) :=
        Prod.ext (add_zero _).symm (zero_add _).symm
      have hm_eq : F (IM.d ((m, 0) : IM.M)) = N.d (F ((m, 0) : IM.M)) := by
        have hd0 : IM.d ((m, 0) : IM.M) = ((M.d m, 0) : IM.M) :=
          Prod.ext (by change M.d m + indSqzOmega _ _ _ _ _ _ _ _ _ _ M 0 = M.d m; rw [map_zero, add_zero])
            (by change (twistExtMod _ _ _ _ _ M).d 0 = 0; rw [map_zero])
        rw [hd0, hF0, hF0, hgd]
      have ht_eq : ∀ s, F (IM.d ((0, s) : IM.M)) = N.d (F ((0, s) : IM.M)) := fun s ↦ by
        induction s using te_induction hC_m hC_d hC_i F_C
            (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M with
        | h0 => simp [show ((0, 0) : IM.M) = 0 from rfl]
        | hadd s₁ s₂ h1 h2 =>
          have : ((0, s₁ + s₂) : IM.M) = ((0, s₁) : IM.M) + ((0, s₂) : IM.M) :=
            Prod.ext (add_zero _).symm rfl
          rw [this, map_add, map_add, map_add, map_add, h1, h2]
        | hsingle i mv yv =>
          induction mv using DirectSum.Decomposition.inductionOn (idemCorner M _ _ _).grading with
          | zero => simp [teSingle, show ((0, 0) : IM.M) = 0 from rfl]
          | add m₁ m₂ h1 h2 =>
            let s₁ := teSingle hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i m₁ yv
            let s₂ := teSingle hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i m₂ yv
            have hs : teSingle hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i (m₁ + m₂) yv =
                s₁ + s₂ := by dsimp only [teSingle, s₁, s₂]; rw [TensorProduct.add_tmul, Pi.single_add]
            rw [hs, show ((0, s₁ + s₂) : IM.M) = ((0, s₁) : IM.M) + ((0, s₂) : IM.M) from
              Prod.ext (add_zero _).symm rfl, map_add, map_add, map_add, map_add, h1, h2]
          | @homogeneous p mv =>
          induction yv using DirectSum.Decomposition.inductionOn
              ((idemRightProj (twistedSqzDGA F_C d hd_sq hd_mem hd_leib) _ _ _).shift (-F_C.K.deg i)).grading with
          | zero => simp [teSingle, show ((0, 0) : IM.M) = 0 from rfl]
          | add y₁ y₂ h1 h2 =>
            let s₁ := teSingle hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i mv.1 y₁
            let s₂ := teSingle hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i mv.1 y₂
            have hs : teSingle hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M i mv.1 (y₁ + y₂) =
                s₁ + s₂ := by dsimp only [teSingle, s₁, s₂]; rw [TensorProduct.tmul_add, Pi.single_add]
            rw [hs, show ((0, s₁ + s₂) : IM.M) = ((0, s₁) : IM.M) + ((0, s₂) : IM.M) from
              Prod.ext (add_zero _).symm rfl, map_add, map_add, map_add, map_add, h1, h2]
          | @homogeneous q yv =>
            let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
            have hbm : ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * yv.1.1) ∈ B.grading (F_C.K.deg i + (q + -F_C.K.deg i)) :=
              SetLike.mul_mem_graded ⟨Submodule.zero_mem _, (TwistCol.basis F_C.K).gen_mem i⟩ yv.2
            have hmm : ((mv.1.1, 0) : IM.M) ∈ IM.grading p := ⟨mv.2, Submodule.zero_mem _⟩
            have hd0 : IM.d ((mv.1.1, 0) : IM.M) = ((M.d mv.1.1, 0) : IM.M) :=
              Prod.ext (by change M.d mv.1.1 + indSqzOmega _ _ _ _ _ _ _ _ _ _ M 0 = M.d mv.1.1; rw [map_zero, add_zero])
                (by change (twistExtMod _ _ _ _ _ M).d 0 = 0; rw [map_zero])
            rw [show ((0, teSingle hC_m hC_d hC_i F_C _ M i mv.1 yv.1) : IM.M) =
                op ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * yv.1.1) • ((mv.1.1, 0) : IM.M) from
                indSqzMod_zero_single hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M i mv.1 yv.1,
              IM.leibniz p _ _ _ hmm hbm, map_add, map_zsmul, hFsm, hFsm, hFsm,
              N.leibniz p _ _ _ (show F ((mv.1.1, 0) : IM.M) ∈ N.grading p from
                hF0 mv.1.1 ▸ g.map_grading p mv.1.1 mv.2) hbm,
              hd0, hF0, hF0, hgd]
      change F (IM.d ((m, t) : IM.M)) = N.d (F ((m, t) : IM.M))
      rw [hmt, map_add, map_add, map_add, map_add, hm_eq, ht_eq] }

lemma indSqzLift_comp_unit {M : DifferentialGradedModule.{0, 0, 0} C}
    {N : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)}
    (g : M ⟶ restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) N) :
    indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M ≫
      (restrictScalarsFunctor (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)).map
        (indSqzLift hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib g) = g :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun m ↦
    indSqzLiftLin_zero hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib g.toFun m)

lemma indSqzLift_unique {M : DifferentialGradedModule.{0, 0, 0} C}
    {N : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)}
    (f : indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M ⟶ N) :
    indSqzLift hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
      (indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M ≫
        (restrictScalarsFunctor (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)).map f) = f := by
  let IM := indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
  let F := indSqzLift hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
    (indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M ≫
      (restrictScalarsFunctor (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)).map f)
  have h0 : ∀ m : M.M, F.toFun ((m, 0) : IM.M) = f.toFun ((m, 0) : IM.M) := fun m ↦
    indSqzLiftLin_zero hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
      (DifferentialGradedModule.Hom.toFun (indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd
        hd_sq hd_mem hd_leib M ≫
        (restrictScalarsFunctor (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)).map f)) m
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; rintro ⟨m, t⟩
  have hmt : ((m, t) : IM.M) = ((m, 0) : IM.M) + ((0, t) : IM.M) :=
    Prod.ext (add_zero _).symm (zero_add _).symm
  rw [hmt, map_add, map_add, h0]
  clear hmt
  congr 1
  induction t using te_induction hC_m hC_d hC_i F_C
      (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M with
  | h0 => rw [show ((0, 0) : IM.M) = 0 from rfl, map_zero, map_zero]
  | hadd t₁ t₂ h1 h2 =>
    rw [show ((0, t₁ + t₂) : IM.M) = ((0, t₁) : IM.M) + ((0, t₂) : IM.M) from
      Prod.ext (add_zero _).symm rfl, map_add, map_add, h1, h2]
  | hsingle i mv yv =>
    let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
    letI : Module B.Aᵐᵒᵖ IM.M := IM.rmodule
    letI : Module B.Aᵐᵒᵖ (M.M × (twistExtMod hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M).M) := IM.rmodule
    have hzs := indSqzMod_zero_single hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M i mv yv
    change F.toFun ((0, teSingle _ _ _ _ _ _ i mv yv) : IM.M) = f.toFun ((0, teSingle _ _ _ _ _ _ i mv yv) : IM.M)
    rw [show ((0, teSingle _ _ _ _ _ _ i mv yv) : IM.M) =
      op ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * yv.1) • ((mv.1, 0) : IM.M) from hzs,
      F.map_smul, f.map_smul, h0]

/-- Lift a `C`-linear homotopy to a `B`-linear homotopy out of `indSqzMod`. -/
def indSqzLiftHomotopy {M : DifferentialGradedModule.{0, 0, 0} C}
    {N : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)}
    {f₁ f₂ : indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M ⟶ N}
    (H : Homotopy
      (indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M ≫
        (restrictScalarsFunctor (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)).map f₁)
      (indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M ≫
        (restrictScalarsFunctor (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)).map f₂)) :
    Homotopy f₁ f₂ := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let IM := indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
  letI : Module B.Aᵐᵒᵖ N.M := N.rmodule
  letI : Module B.Aᵐᵒᵖ IM.M := IM.rmodule
  letI : Module B.Aᵐᵒᵖ (M.M × (twistExtMod hC_m hC_d hC_i F_C incl M).M) := IM.rmodule
  let HR : M.M →ₗ[R] N.M :=
    { toFun := fun m ↦ H.toLinearMap m
      map_add' := H.toLinearMap.map_add
      map_smul' := fun r m ↦ by
        have h1 := H.toLinearMap.map_smul (op (algebraMap R C.A r)) m
        rw [op_algebraMap_smul M r m] at h1
        exact h1.trans (op_algebraMap_smul (restrictScalars incl N) r (H.toLinearMap m)) }
  let L := indSqzLiftLin hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib HR
  have hLsm : ∀ x b, L (op b • x) = op b • L x :=
    indSqzLiftLin_smul hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib HR
      (fun m c ↦ H.toLinearMap.map_smul (op c) m)
  have hL0 : ∀ m : M.M, L ((m, 0) : IM.M) = HR m :=
    indSqzLiftLin_zero hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib HR
  have hLm : ∀ p (x : IM.M), x ∈ IM.grading p → L x ∈ N.grading (p - 1) := fun p x hx ↦
    N.mem_grading_congr (by omega)
      (indSqzLiftLin_mem hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib HR (-1)
        (fun q m hm ↦ N.mem_grading_congr (by omega) (H.map_grading q m hm)) hx)
  exact
    { toLinearMap :=
        { toFun := L, map_add' := L.map_add, map_smul' := fun b x ↦ hLsm x b.unop }
      map_grading := hLm
      homotopy_eq := fun ⟨m, t⟩ ↦ by
        have hmt : ((m, t) : IM.M) = ((m, 0) : IM.M) + ((0, t) : IM.M) :=
          Prod.ext (add_zero _).symm (zero_add _).symm
        have hm_eq : ∀ mv : M.M,
            f₁.toFun ((mv, 0) : IM.M) - f₂.toFun ((mv, 0) : IM.M) =
              N.d (L ((mv, 0) : IM.M)) + L (IM.d ((mv, 0) : IM.M)) := fun mv ↦ by
          have hd0 : IM.d ((mv, 0) : IM.M) = ((M.d mv, 0) : IM.M) :=
            Prod.ext (by change M.d mv + indSqzOmega _ _ _ _ _ _ _ _ _ _ M 0 = M.d mv; rw [map_zero, add_zero])
              (by change (twistExtMod _ _ _ _ _ M).d 0 = 0; rw [map_zero])
          rw [hd0, hL0, hL0]; exact H.homotopy_eq mv
        have ht_eq : ∀ s, f₁.toFun ((0, s) : IM.M) - f₂.toFun ((0, s) : IM.M) =
            N.d (L ((0, s) : IM.M)) + L (IM.d ((0, s) : IM.M)) := fun s ↦ by
          induction s using te_induction hC_m hC_d hC_i F_C incl M with
          | h0 => simp [show ((0, 0) : IM.M) = 0 from rfl]
          | hadd s₁ s₂ h1 h2 =>
            rw [show ((0, s₁ + s₂) : IM.M) = ((0, s₁) : IM.M) + ((0, s₂) : IM.M) from
              Prod.ext (add_zero _).symm rfl]
            simp only [map_add]
            calc _ = (f₁.toFun ((0, s₁) : IM.M) - f₂.toFun ((0, s₁) : IM.M)) +
                  (f₁.toFun ((0, s₂) : IM.M) - f₂.toFun ((0, s₂) : IM.M)) := by abel
              _ = _ := by rw [h1, h2]; abel
          | hsingle i mv yv =>
          induction mv using DirectSum.Decomposition.inductionOn (idemCorner M _ _ _).grading with
          | zero => simp [teSingle, show ((0, 0) : IM.M) = 0 from rfl]
          | add m₁ m₂ h1 h2 =>
            let s₁ := teSingle hC_m hC_d hC_i F_C incl M i m₁ yv
            let s₂ := teSingle hC_m hC_d hC_i F_C incl M i m₂ yv
            have hs : teSingle hC_m hC_d hC_i F_C incl M i (m₁ + m₂) yv = s₁ + s₂ := by
              dsimp only [teSingle, s₁, s₂]; rw [TensorProduct.add_tmul, Pi.single_add]
            rw [hs, show ((0, s₁ + s₂) : IM.M) = ((0, s₁) : IM.M) + ((0, s₂) : IM.M) from
              Prod.ext (add_zero _).symm rfl]
            simp only [map_add]
            calc _ = (f₁.toFun ((0, s₁) : IM.M) - f₂.toFun ((0, s₁) : IM.M)) +
                  (f₁.toFun ((0, s₂) : IM.M) - f₂.toFun ((0, s₂) : IM.M)) := by abel
              _ = _ := by rw [h1, h2]; abel
          | @homogeneous p mv =>
          induction yv using DirectSum.Decomposition.inductionOn
              ((idemRightProj B _ _ _).shift (-F_C.K.deg i)).grading with
          | zero => simp [teSingle, show ((0, 0) : IM.M) = 0 from rfl]
          | add y₁ y₂ h1 h2 =>
            let s₁ := teSingle hC_m hC_d hC_i F_C incl M i mv.1 y₁
            let s₂ := teSingle hC_m hC_d hC_i F_C incl M i mv.1 y₂
            have hs : teSingle hC_m hC_d hC_i F_C incl M i mv.1 (y₁ + y₂) = s₁ + s₂ := by
              dsimp only [teSingle, s₁, s₂]; rw [TensorProduct.tmul_add, Pi.single_add]
            rw [hs, show ((0, s₁ + s₂) : IM.M) = ((0, s₁) : IM.M) + ((0, s₂) : IM.M) from
              Prod.ext (add_zero _).symm rfl]
            simp only [map_add]
            calc _ = (f₁.toFun ((0, s₁) : IM.M) - f₂.toFun ((0, s₁) : IM.M)) +
                  (f₁.toFun ((0, s₂) : IM.M) - f₂.toFun ((0, s₂) : IM.M)) := by abel
              _ = _ := by rw [h1, h2]; abel
          | @homogeneous q yv =>
            have hbm : ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * yv.1.1) ∈ B.grading (F_C.K.deg i + (q + -F_C.K.deg i)) :=
              SetLike.mul_mem_graded ⟨Submodule.zero_mem _, (TwistCol.basis F_C.K).gen_mem i⟩ yv.2
            have hmm : ((mv.1.1, 0) : IM.M) ∈ IM.grading p := ⟨mv.2, Submodule.zero_mem _⟩
            rw [show ((0, teSingle hC_m hC_d hC_i F_C incl M i mv.1 yv.1) : IM.M) =
                op ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * yv.1.1) • ((mv.1.1, 0) : IM.M) from
                indSqzMod_zero_single hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M i mv.1 yv.1,
              f₁.map_smul, f₂.map_smul, ← smul_sub, hm_eq mv.1.1, smul_add, hLsm,
              N.leibniz (p - 1) _ _ _ (hLm p _ hmm) hbm, IM.leibniz p _ _ _ hmm hbm,
              map_add, map_zsmul, hLsm, hLsm, fte_negOnePow_sub_one, neg_smul]
            abel
        change f₁.toFun ((m, t) : IM.M) - f₂.toFun ((m, t) : IM.M) =
          N.d (L ((m, t) : IM.M)) + L (IM.d ((m, t) : IM.M))
        rw [hmt]; simp only [map_add]
        calc _ = (f₁.toFun ((m, 0) : IM.M) - f₂.toFun ((m, 0) : IM.M)) +
              (f₁.toFun ((0, t) : IM.M) - f₂.toFun ((0, t) : IM.M)) := by abel
          _ = _ := by rw [hm_eq m, ht_eq t]; abel }

lemma kProj_indSqzMod {M : DifferentialGradedModule.{0, 0, 0} C} (hM : kProj C M) :
    kProj (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)
      (indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN f ↦ ?_
  have hNc : (restrictScalars incl N).toCochainComplex.Acyclic := hN
  have h0 := (General.leftOrthogonal_acyclic_iff _).1 hM (restrictScalars incl N) hNc
    (indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M ≫ (restrictScalarsFunctor incl).map f)
  obtain ⟨H⟩ := h0
  exact ⟨by simpa [CategoryTheory.Limits.comp_zero] using
    indSqzLiftHomotopy hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib (f₂ := 0) H⟩

/-- Functoriality of `indSqzMod`. -/
def indSqzMap {P M : DifferentialGradedModule.{0, 0, 0} C} (u : P ⟶ M) :
    indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P ⟶
      indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M :=
  indSqzLift hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
    (u ≫ indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M)

set_option maxHeartbeats 800000 in
lemma indSqzMap_isIso_Q_of_fd (Cfd : FiniteDirectedDGA R) {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData Cfd.toDGA Cfd.idem ι)
    (wt : ι → ℕ) (hwt : ∀ j i, F_C.K.δ j i ≠ 0 → wt j < wt i)
    (hsq : ∀ i j (c : Cfd.toDGA.A), Cfd.idem (F_C.vR i) * c * Cfd.idem (F_C.vL j) = 0)
    (d hd_fst hd_snd hd_sq hd_mem hd_leib)
    {P M : DifferentialGradedModule.{0, 0, 0} Cfd.toDGA} (u : P ⟶ M)
    (hu : IsIso ((quasiIsomorphisms' Cfd.toDGA).Q.map ((toHomotopyCategory Cfd.toDGA).map u))) :
    IsIso ((quasiIsomorphisms' (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)).Q.map
      ((toHomotopyCategory _).map
        (indSqzMap Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib u))) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let f := indSqzMap Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib u
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff, FiniteDirectedDGA.acyclic_iff_exists_d_eq] at hu ⊢
  let KC := twistExtMod Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl (coneModule u)
  let KP := twistExtMod Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P
  let KM := twistExtMod Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl M
  have hKC_acyc : ∀ n (x : KC.M), x ∈ KC.grading (n + 1) → KC.d x = 0 →
      ∃ y ∈ KC.grading n, KC.d y = x := by
    refine acyclic_twistExtMod Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C wt hwt incl (coneModule u)
      fun i n x hxm hxd ↦ ?_
    let L := idemCorner (coneModule u) (Cfd.idem (F_C.vL i)) (Cfd.idem_deg0 _) (Cfd.idem_d _)
    let Y := idemRightProj B (incl.toAlgebraHom (Cfd.idem (F_C.vR i)))
      (incl.map_grading 0 _ (Cfd.idem_deg0 _))
      ((incl.map_d _).symm.trans (by rw [Cfd.idem_d, map_zero]))
    have hL_acyc : ∀ k (z : L.M), z ∈ L.grading (k + 1) → L.d z = 0 → ∃ w ∈ L.grading k, L.d w = z :=
      acyclic_of_retract
        (i := ({ toFun := (idemCornerSub (coneModule u) (Cfd.idem (F_C.vL i))).subtype
                 map_smul := fun z (r : R) ↦ by
                   change r • z.1 = op (algebraMap R Cfd.toDGA.A r) • z.1
                   exact (op_algebraMap_smul (coneModule u) r z.1).symm
                 map_grading := fun _ _ h ↦ h, map_d := rfl } :
          L ⟶ restrictScalars (baseHom Cfd.toDGA) (coneModule u)))
        (r := { toFun := { toFun := fun (z : (coneModule u).M) ↦ ⟨op (Cfd.idem (F_C.vL i)) • z, by
                              change op _ • op _ • z = _; rw [← mul_smul, ← op_mul, Cfd.idem_self]⟩
                           map_add' := fun _ _ ↦ Subtype.ext (smul_add _ _ _)
                           map_smul' := fun r _ ↦ Subtype.ext (smul_comm _ r _) }
                map_smul := fun (z : (coneModule u).M) (r : R) ↦ Subtype.ext (by
                  change op (Cfd.idem (F_C.vL i)) • op (algebraMap R Cfd.toDGA.A r) • z =
                    r • op (Cfd.idem (F_C.vL i)) • z
                  rw [op_algebraMap_smul, smul_comm])
                map_grading := fun k (z : (coneModule u).M) hz ↦
                  (coneModule u).mem_grading_congr (by omega)
                    ((coneModule u).smul_mem k 0 z _ hz (Cfd.idem_deg0 _))
                map_d := LinearMap.ext fun (z : (coneModule u).M) ↦ Subtype.ext (by
                  change op (Cfd.idem (F_C.vL i)) • (coneModule u).d z =
                    (coneModule u).d (op (Cfd.idem (F_C.vL i)) • z)
                  exact (d_op_idem_smul (coneModule u) (Cfd.idem_deg0 _) (Cfd.idem_d _) z).symm) })
        (fun z ↦ Subtype.ext z.2) hu
    let CR := restrictScalars (baseHom Cfd.toDGA) (regularModule Cfd.toDGA)
    let incY : Y.M →ₗ[R] CR.M :=
      { toFun := fun y ↦ y.1.fst, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let retY : CR.M →ₗ[R] Y.M :=
      { toFun := fun (c : Cfd.toDGA.A) ↦ ⟨⟨Cfd.idem (F_C.vR i) * c, 0⟩, SquareZeroExtCarrier.ext
          (by change Cfd.idem _ * (Cfd.idem _ * c) = _; rw [← mul_assoc, Cfd.idem_self])
          (by change SquareZeroExtCarrier.leftAct (Cfd.idem (F_C.vR i)) 0 +
                op (Cfd.idem (F_C.vR i) * c) • (0 : (bimOf (TwistCol.module F_C.K)).rightModule.M) = 0
              rw [SquareZeroExtCarrier.leftAct_zero_right, smul_zero, add_zero])⟩
        map_add' := fun _ _ ↦ Subtype.ext (SquareZeroExtCarrier.ext (mul_add _ _ _) (add_zero _).symm)
        map_smul' := fun _ _ ↦ Subtype.ext (SquareZeroExtCarrier.ext (mul_smul_comm _ _ _) (smul_zero _).symm) }
    have hret_inc : ∀ y : Y.M, retY (incY y) = y := fun y ↦ Subtype.ext (by
      have hy := y.2
      have hfst : Cfd.idem (F_C.vR i) * y.1.fst = y.1.fst := congrArg SquareZeroExtCarrier.fst hy
      exact SquareZeroExtCarrier.ext hfst (sqz_proj_snd_eq_zero Cfd.idem_deg0 F_C hsq i hy).symm)
    have hinc_d : ∀ y : Y.M, incY (Y.d y) = CR.d (incY y) := fun y ↦ by
      change (d y.1).fst = Cfd.toDGA.d y.1.fst
      rw [sqz_d_of_snd_zero F_C d hd_fst hd_snd (sqz_proj_snd_eq_zero Cfd.idem_deg0 F_C hsq i y.2)]
    have hret_d : ∀ c : Cfd.toDGA.A, retY (CR.d c) = Y.d (retY c) := fun c ↦ Subtype.ext (by
      change (⟨Cfd.idem (F_C.vR i) * Cfd.toDGA.d c, 0⟩ : B.A) = d ⟨Cfd.idem (F_C.vR i) * c, 0⟩
      rw [sqz_d_of_snd_zero F_C d hd_fst hd_snd rfl]
      refine congrArg (fun z ↦ (⟨z, 0⟩ : B.A)) ?_
      induction c using DirectSum.Decomposition.inductionOn Cfd.toDGA.grading with
      | zero => simp
      | add _ _ h1 h2 => simp only [mul_add, map_add, h1, h2]
      | @homogeneous q c =>
        rw [Cfd.toDGA.leibniz 0 q _ c.1 (Cfd.idem_deg0 _) c.2, Cfd.idem_d, zero_mul, zero_add,
          Int.negOnePow_zero, Units.val_one, one_zsmul])
    let ii : (extG L Y).M →ₗ[R] (extG L CR).M := TensorProduct.map LinearMap.id incY
    let rr : (extG L CR).M →ₗ[R] (extG L Y).M := TensorProduct.map LinearMap.id retY
    letI : Module B.Aᵐᵒᵖ (extG L Y).M := (extG L Y).rmodule
    have hE_acyc : ∀ k (z : (extG L Y).M), z ∈ (extG L Y).grading (k + 1) → (extG L Y).d z = 0 →
        ∃ w ∈ (extG L Y).grading k, (extG L Y).d w = z :=
      acyclic_of_retract
        (M := restrictScalars (baseHom B) (extG L Y))
        (N := extG L CR)
        (i := ({ toFun := ii
                 map_smul := fun (z : (extG L Y).M) r ↦ by
                   letI : Module (degreeZero R R).Aᵐᵒᵖ (extG L CR).M := (extG L CR).rmodule
                   change ii (op (algebraMap R B.A (show R from r)) • z) =
                     op (algebraMap R (degreeZero R R).A (show R from r)) • ii z
                   rw [op_algebraMap_smul (extG L Y), map_smul, op_algebraMap_smul (extG L CR)]
                 map_grading := fun k z hz ↦ by
                   refine Submodule.span_induction (p := fun z _ ↦ ii z ∈ (extG L CR).grading k)
                     ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
                     (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
                     (show z ∈ dgExtGrading _ _ k from hz)
                   rintro _ ⟨a, b, l, y, hl, hy, hab, rfl⟩
                   exact Submodule.subset_span ⟨a, b, l, incY y, hl, hy.1, hab, rfl⟩
                 map_d := LinearMap.ext fun z ↦ TensorProduct.inductionOn z
                   (fun l y ↦ by
                     induction l using DirectSum.Decomposition.inductionOn L.grading with
                     | zero => simp
                     | add _ _ h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
                     | @homogeneous p l =>
                       change ii ((extG L Y).d (l.1 ⊗ₜ[R] y)) = (extG L CR).d (l.1 ⊗ₜ[R] incY y)
                       rw [extG_d_tmul L Y l.2, extG_d_tmul L CR l.2, map_add, map_zsmul]
                       change L.d l.1 ⊗ₜ[R] incY y + (p.negOnePow : ℤ) • (l.1 ⊗ₜ[R] incY (Y.d y)) = _
                       rw [hinc_d])
                   (fun _ _ h1 h2 ↦ by simp only [map_add, LinearMap.comp_apply] at *; rw [h1, h2]) } :
          restrictScalars (baseHom B) (extG L Y) ⟶ extG L CR))
        (r := ({ toFun := rr
                 map_smul := fun (z : (extG L CR).M) r ↦ by
                   letI : Module (degreeZero R R).Aᵐᵒᵖ (extG L CR).M := (extG L CR).rmodule
                   change rr (op (algebraMap R (degreeZero R R).A (show R from r)) • z) =
                     op (algebraMap R B.A (show R from r)) • (rr z : (extG L Y).M)
                   rw [op_algebraMap_smul (extG L CR), map_smul, op_algebraMap_smul (extG L Y)]
                 map_grading := fun k z hz ↦ by
                   refine Submodule.span_induction (p := fun z _ ↦ rr z ∈ (extG L Y).grading k)
                     ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
                     (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
                     (show z ∈ dgExtGrading _ _ k from hz)
                   rintro _ ⟨a, b, l, c, hl, hc, hab, rfl⟩
                   exact Submodule.subset_span ⟨a, b, l, retY c, hl,
                     ⟨(show 0 + b = b by omega) ▸ SetLike.mul_mem_graded (Cfd.idem_deg0 _)
                       (show (c : Cfd.toDGA.A) ∈ Cfd.toDGA.grading b from hc), Submodule.zero_mem _⟩, hab, rfl⟩
                 map_d := LinearMap.ext fun z ↦ TensorProduct.inductionOn z
                   (fun l c ↦ by
                     induction l using DirectSum.Decomposition.inductionOn L.grading with
                     | zero => simp
                     | add _ _ h1 h2 => simp only [TensorProduct.add_tmul, map_add, h1, h2]
                     | @homogeneous p l =>
                       change rr ((extG L CR).d (l.1 ⊗ₜ[R] c)) = (extG L Y).d (l.1 ⊗ₜ[R] retY c)
                       rw [extG_d_tmul L CR l.2, extG_d_tmul L Y l.2, map_add, map_zsmul]
                       change L.d l.1 ⊗ₜ[R] retY c + (p.negOnePow : ℤ) • (l.1 ⊗ₜ[R] retY (CR.d c)) = _
                       rw [hret_d])
                   (fun _ _ h1 h2 ↦ by simp only [map_add, LinearMap.comp_apply] at *; rw [h1, h2]) } :
          extG L CR ⟶ restrictScalars (baseHom B) (extG L Y)))
        (fun (z : (extG L Y).M) ↦ TensorProduct.inductionOn (motive := fun z ↦ rr (ii z) = z) z
          (fun l y ↦ show l ⊗ₜ[R] retY (incY y) = l ⊗ₜ[R] y by rw [hret_inc])
          (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2]))
        (fun k z hz hd ↦ acyclic_extG_of_fd Cfd L hL_acyc k z hz hd)
    -- Unshift `teCell i = extG L (Y.shift (-d_i))` to `extG L Y`
    let unsh : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).M →ₗ[R] (extG L Y).M :=
      TensorProduct.map LinearMap.id (LinearMap.id : (Y.shift (-F_C.K.deg i)).M →ₗ[R] Y.M)
    have hx' : x ∈ (extG L Y).grading (n - F_C.K.deg i + 1) := by
      refine Submodule.span_induction (p := fun z _ ↦ z ∈ (extG L Y).grading (n - F_C.K.deg i + 1))
        ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2) (fun r _ _ h ↦ Submodule.smul_mem _ r h)
        (show x ∈ dgExtGrading _ _ (n + 1) from hxm)
      rintro _ ⟨a, b, l, y, hl, hy, hab, rfl⟩
      exact Submodule.subset_span ⟨a, b + -F_C.K.deg i, l, y, hl, hy, by omega, rfl⟩
    let sgnR : L.M →ₗ[R] L.M := if Even (F_C.K.deg i) then LinearMap.id else fdParity L
    let shMap : (extG L Y).M →ₗ[R] (extG L Y).M := TensorProduct.map sgnR LinearMap.id
    have hsgn_m : ∀ k l, l ∈ L.grading k → sgnR l ∈ L.grading k := fun k l hl ↦ by
      dsimp only [sgnR]; split_ifs; exact hl; exact fdParity_mem L hl
    have hsgn_d : ∀ k l, l ∈ L.grading k → sgnR (L.d l) = ((F_C.K.deg i).negOnePow : ℤ) • L.d (sgnR l) := by
      intro k l hl; dsimp only [sgnR]; split_ifs with he
      · rw [Int.negOnePow_even _ he, Units.val_one, one_zsmul]; rfl
      · rw [fdParity_of_mem L (L.d_mem k l hl), fdParity_of_mem L hl, map_zsmul,
          fte_negOnePow_succ, Int.negOnePow_odd _ (Int.not_even_iff_odd.mp he)]; simp
    have hsgn_sq : ∀ l, sgnR (sgnR l) = l := fun l ↦ by
      dsimp only [sgnR]; split_ifs
      · rfl
      · induction l using DirectSum.Decomposition.inductionOn L.grading with
        | zero => simp
        | add _ _ h1 h2 => simp only [map_add, h1, h2]
        | @homogeneous p l =>
          rw [fdParity_of_mem L l.2, map_zsmul, fdParity_of_mem L l.2, smul_smul,
            fte_negOnePow_sq, one_smul]
    have hsh_d : ∀ z : (extG L Y).M,
        (extG L Y).d (shMap z) = ((F_C.K.deg i).negOnePow : ℤ) •
          shMap ((teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).d z) :=
      fun z ↦ TensorProduct.inductionOn z
        (fun l y ↦ by
          induction l using DirectSum.Decomposition.inductionOn L.grading with
          | zero => simp
          | add _ _ h1 h2 => simp only [TensorProduct.add_tmul, map_add, smul_add, h1, h2]
          | @homogeneous p l =>
            change (extG L Y).d (sgnR l.1 ⊗ₜ[R] y) =
              ((F_C.K.deg i).negOnePow : ℤ) • shMap ((extG L (Y.shift (-F_C.K.deg i))).d (l.1 ⊗ₜ[R] y))
            rw [extG_d_tmul L Y (hsgn_m p l.1 l.2), extG_d_tmul L (Y.shift (-F_C.K.deg i)) l.2,
              map_add, map_zsmul, smul_add]
            change L.d (sgnR l.1) ⊗ₜ[R] y + (p.negOnePow : ℤ) • (sgnR l.1 ⊗ₜ[R] Y.d y) =
              ((F_C.K.deg i).negOnePow : ℤ) • (sgnR (L.d l.1) ⊗ₜ[R] y) +
              ((F_C.K.deg i).negOnePow : ℤ) • (p.negOnePow : ℤ) •
                (sgnR l.1 ⊗ₜ[R] (show Y.M from (Y.shift (-F_C.K.deg i)).d y))
            have hsd : (show Y.M from (Y.shift (-F_C.K.deg i)).d y) = ((-F_C.K.deg i).negOnePow : ℤ) • Y.d y := by
              rw [shift_d, Units.smul_def]; rfl
            have hzL : ∀ (c : ℤ) (a : L.M) (b : Y.M), (c • a) ⊗ₜ[R] b = c • (a ⊗ₜ[R] b) := fun c a b ↦ by
              rw [← Int.cast_smul_eq_zsmul R, TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul]
            have hzR : ∀ (c : ℤ) (a : L.M) (b : Y.M), a ⊗ₜ[R] (c • b) = c • (a ⊗ₜ[R] b) := fun c a b ↦ by
              rw [← Int.cast_smul_eq_zsmul R c b, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
            rw [hsd, hsgn_d p l.1 l.2, hzL, hzR, fte_negOnePow_neg, smul_comm (p.negOnePow : ℤ),
              smul_smul, fte_negOnePow_sq, one_smul, smul_smul, fte_negOnePow_sq, one_smul])
        (fun _ _ h1 h2 ↦ by simp only [map_add, smul_add, h1, h2])
    have hsh_m : ∀ k z, z ∈ (extG L Y).grading k → shMap z ∈ (extG L Y).grading k := fun k z hz ↦ by
      refine Submodule.span_induction (p := fun z _ ↦ shMap z ∈ (extG L Y).grading k)
        ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
        (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
        (show z ∈ dgExtGrading _ _ k from hz)
      rintro _ ⟨a, b, l, y, hl, hy, hab, rfl⟩
      exact Submodule.subset_span ⟨a, b, sgnR l, y, hsgn_m a l hl, hy, hab, rfl⟩
    have hsh_sq : ∀ z, shMap (shMap z) = z := fun z ↦ TensorProduct.inductionOn z
      (fun l y ↦ show sgnR (sgnR l) ⊗ₜ[R] y = l ⊗ₜ[R] y by rw [hsgn_sq])
      (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2])
    obtain ⟨w, hwm, hwd⟩ := hE_acyc (n - F_C.K.deg i) (shMap x) (hsh_m _ x hx')
      (by rw [hsh_d, hxd, map_zero, smul_zero])
    refine ⟨((F_C.K.deg i).negOnePow : ℤ) • shMap w, Submodule.smul_of_tower_mem _ _ ?_, ?_⟩
    · refine Submodule.span_induction (p := fun z _ ↦ z ∈ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).grading n)
        ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2) (fun r _ _ h ↦ Submodule.smul_mem _ r h)
        (show shMap w ∈ dgExtGrading _ _ (n - F_C.K.deg i) from hsh_m _ w hwm)
      rintro _ ⟨a, b, l, y, hl, hy, hab, rfl⟩
      exact Submodule.subset_span ⟨a, b + F_C.K.deg i, l, y, hl,
        Y.mem_grading_congr (by omega) hy, by omega, rfl⟩
    · have h1 := hsh_d (shMap w)
      rw [hsh_sq, hwd] at h1
      have h2 := congrArg (((F_C.K.deg i).negOnePow : ℤ) • ·) (congrArg shMap h1.symm)
      rw [map_zsmul, hsh_sq, smul_smul, fte_negOnePow_sq, one_smul] at h2
      have h3 := congrArg (((F_C.K.deg i).negOnePow : ℤ) • ·) h2
      rw [smul_smul, fte_negOnePow_sq, one_smul, hsh_sq] at h3
      rw [map_zsmul]; exact h3
  -- Short exact sequence 0 → coneModule u → coneModule f → KC → 0 of groundDGA R-modules
  let inlCell (i : ι) : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M i).M →ₗ[R]
      (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).M :=
    TensorProduct.map
      { toFun := fun m ↦ ⟨(m.1, 0), Prod.ext m.2 (smul_zero _)⟩
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero _).symm)
        map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm) } LinearMap.id
  let inrCell (i : ι) : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P i).M →ₗ[R]
      (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).M :=
    TensorProduct.map
      { toFun := fun p ↦ ⟨(0, p.1), Prod.ext (smul_zero _) p.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero _).symm rfl)
        map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (smul_zero _).symm rfl) } LinearMap.id
  let prMCell (i : ι) : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).M →ₗ[R]
      (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M i).M :=
    TensorProduct.map
      { toFun := fun z ↦ ⟨z.1.1, congrArg Prod.fst z.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } LinearMap.id
  let prPCell (i : ι) : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).M →ₗ[R]
      (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P i).M :=
    TensorProduct.map
      { toFun := fun z ↦ ⟨z.1.2, congrArg Prod.snd z.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } LinearMap.id
  let inlT : KM.M →ₗ[R] KC.M :=
    { toFun := fun t i ↦ inlCell i (t i)
      map_add' := fun _ _ ↦ funext fun i ↦ map_add _ _ _
      map_smul' := fun r t ↦ funext fun i ↦ map_smul (inlCell i) r (t i) }
  let inrT : KP.M →ₗ[R] KC.M :=
    { toFun := fun s i ↦ inrCell i (s i)
      map_add' := fun _ _ ↦ funext fun i ↦ map_add _ _ _
      map_smul' := fun r s ↦ funext fun i ↦ map_smul (inrCell i) r (s i) }
  have hprM_inl : ∀ i (t : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M i).M), prMCell i (inlCell i t) = t := fun i t ↦ TensorProduct.inductionOn t
    (fun _ _ ↦ rfl) (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2])
  have hprM_inr : ∀ i (s : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P i).M), prMCell i (inrCell i s) = 0 := fun i s ↦ TensorProduct.inductionOn s
    (fun _ _ ↦ TensorProduct.zero_tmul _ _) (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2, add_zero])
  have hprP_inl : ∀ i (t : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M i).M), prPCell i (inlCell i t) = 0 := fun i t ↦ TensorProduct.inductionOn t
    (fun _ _ ↦ TensorProduct.zero_tmul _ _) (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2, add_zero])
  have hprP_inr : ∀ i (s : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P i).M), prPCell i (inrCell i s) = s := fun i s ↦ TensorProduct.inductionOn s
    (fun _ _ ↦ rfl) (fun _ _ h1 h2 ↦ by rw [map_add, map_add, h1, h2])
  have hsum_cell : ∀ i (z : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).M),
      inlCell i (prMCell i z) + inrCell i (prPCell i z) = z := fun i z ↦ TensorProduct.inductionOn z
    (fun c y ↦ by
      have hc1 : op (Cfd.idem (F_C.vL i)) • c.1.1 = c.1.1 := congrArg Prod.fst (show op (Cfd.idem (F_C.vL i)) • c.1 = c.1 from c.2)
      have hc2 : op (Cfd.idem (F_C.vL i)) • c.1.2 = c.1.2 := congrArg Prod.snd (show op (Cfd.idem (F_C.vL i)) • c.1 = c.1 from c.2)
      have hc : (⟨(c.1.1, 0), Prod.ext hc1 (smul_zero _)⟩ :
          (idemCorner (coneModule u) (Cfd.idem (F_C.vL i)) (Cfd.idem_deg0 _) (Cfd.idem_d _)).M) +
          ⟨(0, c.1.2), Prod.ext (smul_zero _) hc2⟩ = c :=
        Subtype.ext (Prod.ext (add_zero c.1.1) (zero_add c.1.2))
      change (⟨(c.1.1, 0), _⟩ ⊗ₜ[R] y) + (⟨(0, c.1.2), _⟩ ⊗ₜ[R] y) = c ⊗ₜ[R] y
      rw [← TensorProduct.add_tmul, hc])
    (fun x₁ x₂ h1 h2 ↦ by
      simp only [map_add]
      calc _ = (inlCell i (prMCell i x₁) + inrCell i (prPCell i x₁)) +
            (inlCell i (prMCell i x₂) + inrCell i (prPCell i x₂)) := by abel
        _ = x₁ + x₂ := by rw [h1, h2])
  have hinl_d : ∀ t, inlT (KM.d t) = KC.d (inlT t) := fun t ↦ by
    induction t using te_induction Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl M with
    | h0 => simp
    | hadd _ _ h1 h2 => simp only [map_add, h1, h2]
    | hsingle i mv yv =>
    induction mv using DirectSum.Decomposition.inductionOn (idemCorner M _ _ _).grading with
    | zero => simp [teSingle]
    | add _ _ h1 h2 =>
      simp only [teSingle, TensorProduct.add_tmul, Pi.single_add, map_add] at *; rw [h1, h2]
    | @homogeneous p mv =>
      let cM : (idemCorner (coneModule u) (Cfd.idem (F_C.vL i)) (Cfd.idem_deg0 _) (Cfd.idem_d _)).M :=
        ⟨(mv.1.1, 0), Prod.ext mv.1.2 (smul_zero _)⟩
      have hcM : cM ∈ (idemCorner (coneModule u) (Cfd.idem (F_C.vL i)) (Cfd.idem_deg0 _) (Cfd.idem_d _)).grading p :=
        ⟨mv.2, Submodule.zero_mem _⟩
      funext j
      change inlCell j ((teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M j).d
            (Pi.single (M := fun k ↦ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M k).M) i (mv.1 ⊗ₜ[R] yv) j) +
          ∑ l, teDelta Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl M j l (F_C.K.δ j l)
            (Pi.single (M := fun k ↦ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M k).M) i (mv.1 ⊗ₜ[R] yv) l)) =
        (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) j).d
            (inlCell j (Pi.single (M := fun k ↦ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M k).M) i (mv.1 ⊗ₜ[R] yv) j)) +
          ∑ l, teDelta Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl (coneModule u) j l (F_C.K.δ j l)
            (inlCell l (Pi.single (M := fun k ↦ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M k).M) i (mv.1 ⊗ₜ[R] yv) l))
      simp only [map_add, map_sum]
      congr 1
      · by_cases h : j = i
        · subst h; rw [Pi.single_eq_same]
          change inlCell j ((extG _ _).d (mv.1 ⊗ₜ[R] yv)) = (extG _ _).d (cM ⊗ₜ[R] yv)
          rw [extG_d_tmul _ _ mv.2, extG_d_tmul _ _ hcM, map_add, map_zsmul]
          congr 1
          exact congrArg (· ⊗ₜ[R] yv) (Subtype.ext (Prod.ext (by
            change M.d mv.1.1 = M.d mv.1.1 + u.toFun 0; rw [map_zero, add_zero])
            (by change (0 : P.M) = -P.d 0; rw [map_zero, neg_zero])))
        · simp [Pi.single_eq_of_ne h]
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases h : l = i
        · subst h; rw [Pi.single_eq_same]
          induction F_C.K.δ j l using Env.induction_pt Cfd.toDGA with
          | h0 => simp [teDelta]
          | hadd _ _ h1 h2 =>
            dsimp only [teDelta] at h1 h2 ⊢
            rw [map_add, map_add, LinearMap.add_comp, LinearMap.add_comp, LinearMap.add_apply,
              LinearMap.add_apply, map_add, h1, h2]
          | hpt _ _ r s _ _ =>
            change inlCell j (teDelta0 Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl M j l
                (Env.pt Cfd.toDGA r s) (fdParity _ mv.1 ⊗ₜ[R] yv)) =
              teDelta0 Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl (coneModule u) j l
                (Env.pt Cfd.toDGA r s) (fdParity _ cM ⊗ₜ[R] yv)
            rw [fdParity_of_mem _ mv.2, fdParity_of_mem _ hcM,
              ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_zsmul, map_zsmul, map_zsmul,
              teDelta0_pt, teDelta0_pt]
            refine congrArg (((p.negOnePow : ℤ)) • ·) (congrArg₂ (· ⊗ₜ[R] ·) (Subtype.ext
              (Prod.ext rfl (smul_zero _).symm)) rfl)
        · simp [Pi.single_eq_of_ne h]
  let IP := indSqzMod Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P
  let IM := indSqzMod Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
  have hf_p0 : ∀ (p : P.M), f.toFun ((p, 0) : IP.M) = ((u.toFun p, 0) : IM.M) := fun p ↦
    indSqzLiftLin_zero Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
      (DifferentialGradedModule.Hom.toFun (u ≫ indSqzUnit Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C hsq d
        hd_fst hd_snd hd_sq hd_mem hd_leib M)) p
  have hf_zero_single : ∀ i mv yv,
      f.toFun ((0, teSingle Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P i mv yv) : IP.M) =
        ((0, teSingle Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl M i
          ⟨u.toFun mv.1, by change op _ • u.toFun mv.1 = _; rw [← u.map_smul, mv.2]⟩ yv) : IM.M) := fun i mv yv ↦ by
    letI : Module B.Aᵐᵒᵖ IP.M := IP.rmodule
    letI : Module B.Aᵐᵒᵖ IM.M := IM.rmodule
    letI : Module B.Aᵐᵒᵖ (P.M × KP.M) := IP.rmodule
    letI : Module B.Aᵐᵒᵖ (M.M × KM.M) := IM.rmodule
    have h1 := indSqzMod_zero_single Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C hsq d hd_fst hd_snd
      hd_sq hd_mem hd_leib P i mv yv
    have h2 := indSqzMod_zero_single Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C hsq d hd_fst hd_snd
      hd_sq hd_mem hd_leib M i ⟨u.toFun mv.1, by change op _ • u.toFun mv.1 = _; rw [← u.map_smul, mv.2]⟩ yv
    rw [show ((0, teSingle Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P i mv yv) : IP.M) =
      op ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * yv.1) • ((mv.1, 0) : IP.M) from h1,
      f.map_smul, hf_p0 mv.1]
    exact h2.symm
  have hf_fst_eq : ∀ (p : P.M) (s : KP.M), (f.toFun ((p, s) : IP.M)).1 = u.toFun p := fun p s ↦ by
    have h0 : ∀ t, (f.toFun ((0, t) : IP.M)).1 = 0 := fun t ↦ by
      induction t using te_induction Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P with
      | h0 => simp [show ((0, 0) : IP.M) = 0 from rfl]
      | hadd t₁ t₂ h1 h2 =>
        rw [show ((0, t₁ + t₂) : IP.M) = ((0, t₁) : IP.M) + ((0, t₂) : IP.M) from
          Prod.ext (add_zero _).symm rfl, map_add, Prod.fst_add, h1, h2, add_zero]
      | hsingle i mv yv => rw [hf_zero_single]
    rw [show ((p, s) : IP.M) = ((p, 0) : IP.M) + ((0, s) : IP.M) from
      Prod.ext (add_zero _).symm (zero_add _).symm, map_add, Prod.fst_add, h0, add_zero, hf_p0]
  have hf_snd_p0 : ∀ (p : P.M), (f.toFun ((p, 0) : IP.M)).2 = 0 := fun p ↦ by rw [hf_p0]
  have hinr_d : ∀ s, inlT (f.toFun ((0, s) : IP.M)).2 - inrT (KP.d s) = KC.d (inrT s) := fun s ↦ by
    induction s using te_induction Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P with
    | h0 =>
      simp only [show ((0, 0) : IP.M) = 0 from rfl, map_zero, Prod.snd_zero, sub_self]
    | hadd s₁ s₂ h1 h2 =>
      rw [show ((0, s₁ + s₂) : IP.M) = ((0, s₁) : IP.M) + ((0, s₂) : IP.M) from
        Prod.ext (add_zero _).symm rfl,
        map_add f.toFun,
        show (f.toFun ((0, s₁) : IP.M) + f.toFun ((0, s₂) : IP.M)).2 =
          (f.toFun ((0, s₁) : IP.M)).2 + (f.toFun ((0, s₂) : IP.M)).2 from rfl,
        map_add inlT, map_add KP.d, map_add inrT, map_add inrT, map_add KC.d, ← h1, ← h2]
      abel
    | hsingle i mv yv =>
    induction mv using DirectSum.Decomposition.inductionOn (idemCorner P _ _ _).grading with
    | zero =>
      simp only [show teSingle Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P i 0 yv = 0 by simp [teSingle],
        show ((0, 0) : IP.M) = 0 from rfl, map_zero, Prod.snd_zero, sub_self]
    | add m₁ m₂ h1 h2 =>
      let s₁ := teSingle Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P i m₁ yv
      let s₂ := teSingle Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P i m₂ yv
      have hs : teSingle Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P i (m₁ + m₂) yv = s₁ + s₂ := by
        dsimp only [teSingle, s₁, s₂]; rw [TensorProduct.add_tmul, Pi.single_add]
      rw [hs, show ((0, s₁ + s₂) : IP.M) = ((0, s₁) : IP.M) + ((0, s₂) : IP.M) from
        Prod.ext (add_zero _).symm rfl,
        map_add f.toFun,
        show (f.toFun ((0, s₁) : IP.M) + f.toFun ((0, s₂) : IP.M)).2 =
          (f.toFun ((0, s₁) : IP.M)).2 + (f.toFun ((0, s₂) : IP.M)).2 from rfl,
        map_add inlT, map_add KP.d, map_add inrT, map_add inrT, map_add KC.d, ← h1, ← h2]
      abel
    | @homogeneous p mv =>
      let cP : (idemCorner (coneModule u) (Cfd.idem (F_C.vL i)) (Cfd.idem_deg0 _) (Cfd.idem_d _)).M :=
        ⟨(0, mv.1.1), Prod.ext (smul_zero _) mv.1.2⟩
      have hcm : cP ∈ (idemCorner (coneModule u) (Cfd.idem (F_C.vL i)) (Cfd.idem_deg0 _) (Cfd.idem_d _)).grading (p - 1) :=
        ⟨Submodule.zero_mem _, P.mem_grading_congr (by omega) mv.2⟩
      rw [hf_zero_single]
      funext j
      change inlCell j (Pi.single (M := fun k ↦ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M k).M) i
            (⟨u.toFun mv.1.1, by change op _ • u.toFun mv.1.1 = _; rw [← u.map_smul, mv.1.2]⟩ ⊗ₜ[R] yv) j) -
        inrCell j ((teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P j).d
            (Pi.single (M := fun k ↦ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P k).M) i (mv.1 ⊗ₜ[R] yv) j) +
          ∑ l, teDelta Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P j l (F_C.K.δ j l)
            (Pi.single (M := fun k ↦ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P k).M) i (mv.1 ⊗ₜ[R] yv) l)) =
        (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) j).d
            (inrCell j (Pi.single (M := fun k ↦ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P k).M) i (mv.1 ⊗ₜ[R] yv) j)) +
          ∑ l, teDelta Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl (coneModule u) j l (F_C.K.δ j l)
            (inrCell l (Pi.single (M := fun k ↦ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P k).M) i (mv.1 ⊗ₜ[R] yv) l))
      simp only [map_add, map_sum, sub_add_eq_sub_sub]
      rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add]
      refine Eq.trans (add_zero _).symm (Eq.trans ?_ (by
        have ha : ∀ a b c d : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) j).M,
            (a + d) + (b + c) = ((a + b) + c) + d := fun _ _ _ _ ↦ by abel
        exact ha _ _ _ _))
      refine congrArg₂ (· + ·) ?_ ?_
      · by_cases h : j = i
        · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
          change inlCell j _ =
            (show (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) j).M from (extG _ _).d (cP ⊗ₜ[R] yv)) +
            inrCell j (show (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P j).M from (extG _ _).d (mv.1 ⊗ₜ[R] yv))
          rw [extG_d_tmul _ _ mv.2, extG_d_tmul _ _ hcm, map_add, map_zsmul]
          simp only [inlCell, inrCell, fte_negOnePow_sub_one, neg_smul]
          let dY := ((idemRightProj (twistedSqzDGA F_C d hd_sq hd_mem hd_leib) (incl.toAlgebraHom (Cfd.idem (F_C.vR j)))
            (incl.map_grading 0 _ (Cfd.idem_deg0 _))
            ((incl.map_d _).symm.trans (by rw [Cfd.idem_d, map_zero]))).shift (-F_C.K.deg j)).d yv
          let cL : (idemCorner (coneModule u) (Cfd.idem (F_C.vL j)) (Cfd.idem_deg0 _) (Cfd.idem_d _)).M :=
            ⟨(u.toFun mv.1.1, 0), Prod.ext (by change op _ • u.toFun mv.1.1 = _; rw [← u.map_smul, mv.1.2]) (smul_zero _)⟩
          let cR : (idemCorner (coneModule u) (Cfd.idem (F_C.vL j)) (Cfd.idem_deg0 _) (Cfd.idem_d _)).M :=
            ⟨(0, P.d mv.1.1), Prod.ext (smul_zero _) (by
              have := d_op_idem_smul P (Cfd.idem_deg0 (F_C.vL j)) (Cfd.idem_d (F_C.vL j)) mv.1.1
              change op _ • P.d mv.1.1 = _; rw [← this, mv.1.2])⟩
          change cL ⊗ₜ[R] yv =
            ((idemCorner (coneModule u) (Cfd.idem (F_C.vL j)) (Cfd.idem_deg0 _) (Cfd.idem_d _)).d cP ⊗ₜ[R] yv +
              -((p.negOnePow : ℤ) • (cP ⊗ₜ[R] dY))) +
            (cR ⊗ₜ[R] yv + (p.negOnePow : ℤ) • (cP ⊗ₜ[R] dY))
          have hcanc : ∀ (a b c : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) j).M),
              (a + -c) + (b + c) = a + b := fun _ _ _ ↦ by abel
          rw [hcanc, ← TensorProduct.add_tmul]
          exact congrArg (· ⊗ₜ[R] yv) (Subtype.ext (Prod.ext
            (by change u.toFun mv.1.1 = (M.d 0 + u.toFun mv.1.1) + 0; rw [map_zero, zero_add, add_zero])
            (by change (0 : P.M) = -P.d mv.1.1 + P.d mv.1.1; exact (neg_add_cancel _).symm)))
        · simp [Pi.single_eq_of_ne h]
      · refine (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun l _ ↦ ?_)).symm
        by_cases h : l = i
        · subst h; rw [Pi.single_eq_same]
          induction F_C.K.δ j l using Env.induction_pt Cfd.toDGA with
          | h0 => simp [teDelta]
          | hadd _ _ h1 h2 =>
            simp only [teDelta, map_add, LinearMap.add_comp, LinearMap.add_apply] at *
            have ha : ∀ a b c d : (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) j).M,
                (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ ↦ by abel
            exact (ha _ _ _ _).trans (by rw [h1, h2, add_zero])
          | hpt _ _ r s _ _ =>
            change teDelta0 Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl (coneModule u) j l
                (Env.pt Cfd.toDGA r s) (fdParity _ cP ⊗ₜ[R] yv) +
              inrCell j (teDelta0 Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P j l
                (Env.pt Cfd.toDGA r s) (fdParity _ mv.1 ⊗ₜ[R] yv)) = 0
            rw [fdParity_of_mem _ hcm, fdParity_of_mem _ mv.2, ← TensorProduct.smul_tmul',
              ← TensorProduct.smul_tmul', map_zsmul, map_zsmul, map_zsmul,
              teDelta0_pt, teDelta0_pt, fte_negOnePow_sub_one, neg_smul]
            refine neg_add_eq_zero.mpr (congrArg ((p.negOnePow : ℤ) • ·) (congrArg (· ⊗ₜ[R] _)
              (Subtype.ext (Prod.ext (smul_zero _) rfl))))
        · simp [Pi.single_eq_of_ne h]
  have hK_acyc := acyclic_of_gradedSplitSES (A := groundDGA R)
    (K := restrictScalars (baseHom Cfd.toDGA) (coneModule u))
    (L := restrictScalars (baseHom B) (coneModule f))
    (Q := restrictScalars (baseHom B) KC)
    (f := { toFun := { toFun := fun ⟨m, p⟩ ↦ ((m, 0), (p, 0))
                       map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
            map_smul := fun ⟨(m : M.M), (p : P.M)⟩ (r : R) ↦ by
              have hm : op (algebraMap R Cfd.toDGA.A r) • m = op (algebraMap R B.A r).fst • m := by
                simp [B, Algebra.algebraMap_eq_smul_one]
              have hp : op (algebraMap R Cfd.toDGA.A r) • p = op (algebraMap R B.A r).fst • p := by
                simp [B, Algebra.algebraMap_eq_smul_one]
              letI : Module B.Aᵐᵒᵖ KM.M := KM.rmodule
              letI : Module B.Aᵐᵒᵖ KP.M := KP.rmodule
              letI : Module B.Aᵐᵒᵖ IM.M := IM.rmodule
              letI : Module B.Aᵐᵒᵖ IP.M := IP.rmodule
              have h0M : (0 : KM.M) = (show KM.M from fun i ↦ teActElem Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl M i
                  (TwistCol.ent F_C.K (algebraMap R B.A r).snd i) m) +
                  KM.rmodule.toSMul.smul (op (algebraMap R B.A r)) (0 : KM.M) := by
                have hs0 : (algebraMap R B.A r).snd = 0 := by simp [B, Algebra.algebraMap_eq_smul_one]
                funext i; rw [hs0]; change 0 = teActElem _ _ _ _ _ _ i 0 m + (op (algebraMap R B.A r) • (0 : KM.M)) i
                simp [smul_zero]; rfl
              have h0P : (0 : KP.M) = (show KP.M from fun i ↦ teActElem Cfd.idem_deg0 Cfd.idem_d Cfd.idem_self F_C incl P i
                  (TwistCol.ent F_C.K (algebraMap R B.A r).snd i) p) +
                  KP.rmodule.toSMul.smul (op (algebraMap R B.A r)) (0 : KP.M) := by
                have hs0 : (algebraMap R B.A r).snd = 0 := by simp [B, Algebra.algebraMap_eq_smul_one]
                funext i; rw [hs0]; change 0 = teActElem _ _ _ _ _ _ i 0 p + (op (algebraMap R B.A r) • (0 : KP.M)) i
                simp [smul_zero]; rfl
              exact Prod.ext (Prod.ext hm h0M) (Prod.ext hp h0P)
            map_grading := fun _ ⟨m, p⟩ ⟨hm, hp⟩ ↦ ⟨⟨hm, Submodule.zero_mem _⟩, ⟨hp, Submodule.zero_mem _⟩⟩
            map_d := LinearMap.ext fun ⟨m, p⟩ ↦ Prod.ext
              (Prod.ext (by change M.d m + u.toFun p = (M.d m + indSqzOmega _ _ _ _ _ _ _ _ _ _ M 0) +
                  (f.toFun (p, 0)).1; rw [map_zero, add_zero, hf_fst_eq])
                (by change 0 = KM.d 0 + (f.toFun (p, 0)).2; rw [map_zero, hf_snd_p0, add_zero]))
              (Prod.ext (by change -P.d p = -(P.d p + indSqzOmega _ _ _ _ _ _ _ _ _ _ P 0); rw [map_zero, add_zero])
                (by change 0 = -KP.d 0; rw [map_zero, neg_zero])) })
    (g := { toFun := { toFun := fun ⟨⟨_, t⟩, ⟨_, s⟩⟩ ↦ inlT t + inrT s
                       map_add' := fun ⟨⟨_, t₁⟩, ⟨_, s₁⟩⟩ ⟨⟨_, t₂⟩, ⟨_, s₂⟩⟩ ↦ by
                         change inlT (t₁ + t₂) + inrT (s₁ + s₂) = (inlT t₁ + inrT s₁) + (inlT t₂ + inrT s₂)
                         rw [map_add, map_add]; abel
                       map_smul' := fun r ⟨⟨_, t⟩, ⟨_, s⟩⟩ ↦ by
                         change inlT (r • t) + inrT (r • s) = r • (inlT t + inrT s)
                         rw [map_smul, map_smul, smul_add] }
            map_smul := fun x (r : R) ↦ by
              letI : Module B.Aᵐᵒᵖ IM.M := IM.rmodule
              letI : Module B.Aᵐᵒᵖ IP.M := IP.rmodule
              have h1 : op (algebraMap R B.A r) • x.1 = r • x.1 := op_algebraMap_smul IM r x.1
              have h2 : op (algebraMap R B.A r) • x.2 = r • x.2 := op_algebraMap_smul IP r x.2
              have h3 : KC.rmodule.toSMul.smul (op (algebraMap R B.A r)) (inlT x.1.2 + inrT x.2.2) =
                  r • (inlT x.1.2 + inrT x.2.2) := op_algebraMap_smul KC r _
              change inlT (op (algebraMap R B.A r) • x.1).2 + inrT (op (algebraMap R B.A r) • x.2).2 =
                KC.rmodule.toSMul.smul (op (algebraMap R B.A r)) (inlT x.1.2 + inrT x.2.2)
              rw [h1, h2, h3]
              change inlT (r • x.1.2) + inrT (r • x.2.2) = r • (inlT x.1.2 + inrT x.2.2)
              rw [map_smul, map_smul, smul_add]
            map_grading := fun k ⟨⟨_, t⟩, ⟨_, s⟩⟩ ⟨⟨_, ht⟩, ⟨_, hs⟩⟩ i ↦ by
              refine add_mem ?_ ?_
              · refine Submodule.span_induction (p := fun z _ ↦ inlCell i z ∈ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).grading k)
                  ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
                  (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
                  (show t i ∈ dgExtGrading _ _ k from ht i)
                rintro _ ⟨a, b, mv, yv, hm, hy, hab, rfl⟩
                exact Submodule.subset_span ⟨a, b, ⟨(mv.1, 0), Prod.ext mv.2 (smul_zero _)⟩, yv,
                  show ((mv.1, 0) : (coneModule u).M) ∈ (coneModule u).grading a from ⟨hm, Submodule.zero_mem _⟩,
                  hy, hab, rfl⟩
              · refine Submodule.span_induction (p := fun z _ ↦ inrCell i z ∈ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl (coneModule u) i).grading k)
                  ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
                  (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
                  (show s i ∈ dgExtGrading _ _ (k + 1) from hs i)
                rintro _ ⟨a, b, mv, yv, hm, hy, hab, rfl⟩
                exact Submodule.subset_span ⟨a - 1, b, ⟨(0, mv.1), Prod.ext (smul_zero _) mv.2⟩, yv,
                  show ((0, mv.1) : (coneModule u).M) ∈ (coneModule u).grading (a - 1) from
                    ⟨Submodule.zero_mem _, P.mem_grading_congr (by omega) hm⟩,
                  hy, by omega, rfl⟩
            map_d := LinearMap.ext fun ⟨⟨_, t⟩, ⟨p, s⟩⟩ ↦ by
              change inlT (KM.d t + (f.toFun (p, s)).2) + inrT (-KP.d s) = KC.d (inlT t + inrT s)
              have hfps : (f.toFun (p, s)).2 = (f.toFun ((0, s) : IP.M)).2 := by
                rw [show ((p, s) : IP.M) = ((p, 0) : IP.M) + ((0, s) : IP.M) from
                  Prod.ext (add_zero _).symm (zero_add _).symm, map_add, Prod.snd_add, hf_snd_p0, zero_add]
              rw [hfps, map_add, map_neg, map_add, hinl_d, ← hinr_d, sub_eq_add_neg]; abel })
    (sK := { toFun := fun ⟨⟨m, _⟩, ⟨p, _⟩⟩ ↦ (m, p)
             map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
    (sQ := { toFun := fun z ↦ ((0, fun i ↦ prMCell i (z i)), (0, fun i ↦ prPCell i (z i)))
             map_add' := fun _ _ ↦ Prod.ext (Prod.ext (add_zero _).symm (funext fun i ↦ map_add _ _ _))
               (Prod.ext (add_zero _).symm (funext fun i ↦ map_add _ _ _))
             map_smul' := fun r z ↦ Prod.ext (Prod.ext (smul_zero _).symm (funext fun i ↦ map_smul (prMCell i) r (z i)))
               (Prod.ext (smul_zero _).symm (funext fun i ↦ map_smul (prPCell i) r (z i))) })
    (fun _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨hm, _⟩, ⟨hp, _⟩⟩ ↦ ⟨hm, hp⟩)
    (fun k z hz ↦ ⟨⟨Submodule.zero_mem _, fun i ↦ by
        refine Submodule.span_induction (p := fun w _ ↦ prMCell i w ∈ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl M i).grading k)
          ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
          (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
          (show z i ∈ dgExtGrading _ _ k from hz i)
        rintro _ ⟨a, b, mv, yv, hm, hy, hab, rfl⟩
        exact Submodule.subset_span ⟨a, b, _, yv, hm.1, hy, hab, rfl⟩⟩,
      ⟨Submodule.zero_mem _, fun i ↦ by
        refine Submodule.span_induction (p := fun w _ ↦ prPCell i w ∈ (teCell Cfd.idem_deg0 Cfd.idem_d F_C incl P i).grading (k + 1))
          ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
          (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
          (show z i ∈ dgExtGrading _ _ k from hz i)
        rintro _ ⟨a, b, mv, yv, hm, hy, hab, rfl⟩
        exact Submodule.subset_span ⟨a + 1, b, _, yv, hm.2, hy, by omega, rfl⟩⟩⟩)
    (fun _ ↦ rfl)
    (fun z ↦ funext fun i ↦ hsum_cell i (z i))
    (fun ⟨⟨m, t⟩, ⟨p, s⟩⟩ ↦ Prod.ext
      (Prod.ext (add_zero m) (funext fun i ↦ by
        change 0 + prMCell i (inlCell i (t i) + inrCell i (s i)) = t i
        rw [zero_add, map_add, hprM_inl, hprM_inr, add_zero]))
      (Prod.ext (add_zero p) (funext fun i ↦ by
        change 0 + prPCell i (inlCell i (t i) + inrCell i (s i)) = s i
        rw [zero_add, map_add, hprP_inl, hprP_inr, zero_add])))
    hu hKC_acyc
  exact hK_acyc

/-- The differential morphism `indSqzAlpha M : M|_C ⊗_C K_C ⊗_C B ⟶ indSqzMod M|_C` for `M : DGMod B`. -/
def indSqzAlpha (M : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)) :
    twistExtMod hC_m hC_d hC_i F_C (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)
        (restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M) ⟶
      indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
        (restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M) :=
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let MC := restrictScalars incl M
  let u := indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib MC
  have hα := teAlpha_dRight F_C incl hC_m hC_i
    (fun i ↦ (⟨0, TwistCol.gen F_C.K i⟩ : B.A))
    (fun i ↦ ⟨Submodule.zero_mem _, (TwistCol.basis F_C.K).gen_mem i⟩)
    (fun i ↦ sqz_gen_left hC_m hC_i F_C i)
    (fun i ↦ sqz_gen_right hC_m hC_i F_C i)
    (fun i ↦ sqz_d_gen_eq hC_m F_C d hd_fst hd_snd hd_sq hd_mem hd_leib i) u
  teHomOfFamily hC_m hC_d hC_i F_C incl MC _ hα.1 hα.2.1 hα.2.2.1 hα.2.2.2

/-- The augmentation `indSqzAug M : indSqzMod M|_C ⟶ M`. -/
def indSqzAug (M : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)) :
    indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
        (restrictScalars (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib) M) ⟶ M :=
  indSqzLift hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib (𝟙 _)

lemma indSqzAug_comp_alpha
    (M : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)) (k) :
    (indSqzAug hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M).toFun
      ((indSqzAlpha hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M).toFun k) = 0 := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  letI : Module B.Aᵐᵒᵖ M.M := M.rmodule
  letI : Module B.Aᵐᵒᵖ (restrictScalars incl M).M := M.rmodule
  let aug := indSqzAug hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
  let α := indSqzAlpha hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
  induction k using te_induction hC_m hC_d hC_i F_C incl (restrictScalars incl M) with
  | h0 => simp
  | hadd _ _ h1 h2 => simp only [map_add] at *; rw [h1, h2, add_zero]
  | hsingle i mv yv =>
    change aug.toFun (teEval hC_m hC_d hC_i F_C incl _ _ (teSingle _ _ _ _ _ _ i mv yv)) = 0
    rw [teEval_single, aug.map_smul]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sub, aug.map_smul]
    have haug0 : ∀ x : M.M, aug.toFun (x, 0) = x :=
      indSqzLiftLin_zero hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
        (DifferentialGradedModule.Hom.toFun (𝟙 (restrictScalars incl M)))
    change op yv.1 • (aug.toFun (op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • (mv.1 : M.M), 0) -
      op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • aug.toFun ((mv.1 : M.M), 0)) = 0
    rw [haug0, haug0, sub_self, smul_zero]

lemma indSqz_coneToQuot_isIso
    (M : DifferentialGradedModule.{0, 0, 0} (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)) :
    IsIso ((quasiIsomorphisms' (twistedSqzDGA F_C d hd_sq hd_mem hd_leib)).Q.map
      ((toHomotopyCategory _).map (coneToQuotHom
        (indSqzAlpha hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M)
        (indSqzAug hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M)
        (indSqzAug_comp_alpha hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M)))) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let MC := restrictScalars incl M
  let IM := indSqzMod hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib MC
  let KB := twistExtMod hC_m hC_d hC_i F_C incl MC
  letI : Module B.Aᵐᵒᵖ M.M := M.rmodule
  letI : Module B.Aᵐᵒᵖ MC.M := M.rmodule
  letI : IsScalarTower R B.Aᵐᵒᵖ M.M := M.isScalarTower
  letI : Module B.Aᵐᵒᵖ IM.M := IM.rmodule
  letI : Module B.Aᵐᵒᵖ (restrictScalars incl IM).M := IM.rmodule
  letI : Module B.Aᵐᵒᵖ (MC.M × KB.M) := IM.rmodule
  letI : Module B.Aᵐᵒᵖ (M.M × KB.M) := IM.rmodule
  letI : Module B.Aᵐᵒᵖ KB.M := KB.rmodule
  let α := indSqzAlpha hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
  let aug := indSqzAug hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M
  have hα_single : ∀ i mv yv,
      α.toFun (teSingle hC_m hC_d hC_i F_C incl MC i mv yv) =
        (op yv.1 • op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • mv.1,
          -teSingle hC_m hC_d hC_i F_C incl MC i mv yv) := fun i mv yv ↦ by
    change teEval hC_m hC_d hC_i F_C incl MC _ (teSingle _ _ _ _ _ _ i mv yv) = _
    have hzs := indSqzMod_zero_single hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib MC i mv yv
    dsimp only at hzs
    rw [teEval_single]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_sub, ← mul_smul, ← op_mul]
    have hu : (indSqzUnit hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib MC).toFun mv.1 =
        ((mv.1, 0) : IM.M) := rfl
    let m_act : MC.M := op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • (mv.1 : M.M)
    let x1 : IM.M := IM.rmodule.toSMul.smul (op yv.1) ((m_act, (0 : KB.M)) : IM.M)
    let x2 : IM.M := IM.rmodule.toSMul.smul (op ((⟨0, TwistCol.gen F_C.K i⟩ : B.A) * yv.1)) ((mv.1, (0 : KB.M)) : IM.M)
    have hfirst : x1 = (op yv.1 • op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • (mv.1 : M.M), (0 : KB.M)) := by
      have hy := sqz_proj_eq_incl hC_m F_C hsq i yv.2
      have hys0 := sqz_proj_snd_eq_zero hC_m F_C hsq i yv.2
      refine Prod.ext ?_ (funext fun j ↦ ?_)
      · change op yv.1.fst • m_act = op yv.1 • (m_act : M.M)
        exact congrArg (fun z ↦ op z • (m_act : M.M)) hy.symm
      · change teActElem hC_m hC_d hC_i F_C incl MC j (TwistCol.ent F_C.K yv.1.snd j) m_act +
            (op yv.1 • (0 : KB.M)) j = 0
        rw [hys0, smul_zero, Pi.zero_apply, add_zero]; change teActElem _ _ _ _ _ _ j 0 _ = 0; simp
    change x1 - x2 = _
    rw [hfirst, show x2 = _ from hzs.symm]
    exact Prod.ext (sub_zero _) (zero_sub _)
  refine isIso_Q_coneToQuotHom α aug
    (indSqzAug_comp_alpha hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib M)
    (LinearMap.inl R M.M _) (-(LinearMap.snd R M.M _))
    (fun _ _ hm ↦ ⟨hm, Submodule.zero_mem _⟩) (fun _ _ hl ↦ neg_mem hl.2)
    (fun m ↦ indSqzLiftLin_zero hC_m hC_d hC_i F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
      (DifferentialGradedModule.Hom.toFun (𝟙 MC)) m)
    (fun k ↦ by
      induction k using te_induction hC_m hC_d hC_i F_C incl MC with
      | h0 => simp [LinearMap.map_zero]
      | hadd _ _ h1 h2 => simp only [map_add] at *; rw [h1, h2]
      | hsingle i mv yv =>
        change -(α.toFun (teSingle _ _ _ _ _ _ i mv yv)).2 = _
        rw [hα_single, neg_neg])
    (fun ⟨m, t⟩ ↦ by
      have hα_eq : ∀ s, α.toFun (-s) = (-teEval hC_m hC_d hC_i F_C incl MC
          (fun i ↦ { toFun := fun x : MC.M ↦ op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • x
                     map_add' := fun _ _ ↦ smul_add _ _ _
                     map_smul' := fun r _ ↦ smul_comm _ r _ }) s, s) := fun s ↦ by
        induction s using te_induction hC_m hC_d hC_i F_C incl MC with
        | h0 => simp [show (-((0 : KB.M))) = 0 from neg_zero]; rfl
        | hadd _ _ h1 h2 =>
          rw [neg_add, map_add, h1, h2, map_add, neg_add]; rfl
        | hsingle i mv yv =>
          rw [map_neg, hα_single, teEval_single]
          exact Prod.ext rfl (neg_neg _)
      have hres : (α.toFun (-t)).1 = -teEval hC_m hC_d hC_i F_C incl MC
          (fun i ↦ { toFun := fun x : MC.M ↦ op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • x
                     map_add' := fun _ _ ↦ smul_add _ _ _
                     map_smul' := fun r _ ↦ smul_comm _ r _ }) t ∧ (α.toFun (-t)).2 = t := by
        rw [hα_eq t]; exact ⟨rfl, rfl⟩
      apply Prod.ext
      · let x1 : M.M := (α.toFun (-t)).1
        change x1 + aug.toFun (m, t) = m
        let mM : M.M := m
        have haug : aug.toFun ((m, t) : IM.M) = mM + teEval hC_m hC_d hC_i F_C incl MC
            (fun i ↦ { toFun := fun x : MC.M ↦ op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • (x : M.M)
                       map_add' := fun _ _ ↦ smul_add _ _ _
                       map_smul' := fun r _ ↦ smul_comm _ r _ }) t := rfl
        rw [show x1 = -teEval hC_m hC_d hC_i F_C incl MC
            (fun i ↦ { toFun := fun x : MC.M ↦ op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • (x : M.M)
                       map_add' := fun _ _ ↦ smul_add _ _ _
                       map_smul' := fun r _ ↦ smul_comm _ r _ }) t from hres.1,
          haug, add_comm mM, neg_add_cancel_left]
      · change (α.toFun (-t)).2 + 0 = t
        rw [hres.2, add_zero])

end IndSqz

section IndFree

variable {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β : Type}
  (BS : GradedVertexBasis S n β)
  {ι : Type} [Fintype ι] [DecidableEq ι] (F_S : FreeExtData S BS.idem ι)

lemma freeExtOfWord_idem_left (w : ExtIdx BS F_S) {u : Fin n} (hu : w.1 = u) :
    let wT : (freeExtDGA BS F_S).A := freeExtOfWord BS F_S w
    (freeExtIncl BS F_S).toAlgebraHom (BS.idem u) * wT = wT := by
  letI := freeExtRing BS F_S
  change freeExtOfS BS F_S (BS.idem u) * freeExtOfWord BS F_S w = freeExtOfWord BS F_S w
  rw [freeExtOfS_mul_eq, freeExtMulLeftS_idem_ofWord, if_pos hu.symm]

/-- Action of a single alternating word on `X` into `X × (X ⊗_S K_S ⊗_S T)`. -/
def indFreeActWord (X : DifferentialGradedModule.{0, 0, 0} S) (w : ExtIdx BS F_S) :
    X.M →ₗ[R] X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M :=
  match w with
  | ⟨_, _, .base b⟩ =>
    { toFun := fun x ↦ (op (BS.basis b) • x, 0)
      map_add' := fun _ _ ↦ Prod.ext (smul_add _ _ _) (add_zero _).symm
      map_smul' := fun r _ ↦ Prod.ext (smul_comm _ r _) (smul_zero _).symm }
  | ⟨_, v, .cons b i hb rest⟩ =>
    let yw : ((idemRightProj (freeExtDGA BS F_S) ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vR i)))
        ((freeExtIncl BS F_S).map_grading 0 _ (BS.idem_mem _))
        (((freeExtIncl BS F_S).map_d _).symm.trans (by rw [BS.idem_d, map_zero]))).shift (-F_S.K.deg i)).M :=
      ⟨freeExtOfWord BS F_S ⟨F_S.vR i, v, rest⟩, freeExtOfWord_idem_left BS F_S ⟨F_S.vR i, v, rest⟩ rfl⟩
    { toFun := fun x ↦ (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i
        ⟨op (BS.basis b) • x, by
          change op (BS.idem (F_S.vL i)) • op (BS.basis b) • x = op (BS.basis b) • x
          rw [← mul_smul, ← op_mul, BS.basis_mul_idem, if_pos hb]⟩ yw)
      map_add' := fun x₁ x₂ ↦ Prod.ext (add_zero _).symm (by
        have hm : (⟨op (BS.basis b) • (x₁ + x₂), by
              change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, BS.basis_mul_idem, if_pos hb]⟩ :
            (idemCorner X (BS.idem (F_S.vL i)) (BS.idem_mem _) (BS.idem_d _)).M) =
            ⟨op (BS.basis b) • x₁, by
              change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, BS.basis_mul_idem, if_pos hb]⟩ +
            ⟨op (BS.basis b) • x₂, by
              change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, BS.basis_mul_idem, if_pos hb]⟩ :=
          Subtype.ext (smul_add _ _ _)
        dsimp only [teSingle]; rw [hm, TensorProduct.add_tmul, Pi.single_add]; rfl)
      map_smul' := fun r x ↦ Prod.ext (smul_zero _).symm (by
        have hm : (⟨op (BS.basis b) • (r • x), by
              change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, BS.basis_mul_idem, if_pos hb]⟩ :
            (idemCorner X (BS.idem (F_S.vL i)) (BS.idem_mem _) (BS.idem_d _)).M) =
            r • ⟨op (BS.basis b) • x, by
              change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, BS.basis_mul_idem, if_pos hb]⟩ :=
          Subtype.ext (smul_comm _ r _)
        dsimp only [teSingle]; rw [hm, ← TensorProduct.smul_tmul', Pi.single_smul]; rfl) }

/-- Right `T`-action on `X × 0 ⊆ X × (X ⊗_S K_S ⊗_S T)`. -/
def indFreeAct (X : DifferentialGradedModule.{0, 0, 0} S) :
    (freeExtDGA BS F_S).A →ₗ[R]
      X.M →ₗ[R] X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M :=
  freeExtLiftWord BS F_S (indFreeActWord BS F_S X)

lemma indFreeAct_ofWord (X : DifferentialGradedModule.{0, 0, 0} S) (w : ExtIdx BS F_S) (x : X.M) :
    indFreeAct BS F_S X (freeExtOfWord BS F_S w) x = indFreeActWord BS F_S X w x :=
  congrArg (fun f ↦ f x) (freeExtLiftWord_ofWord BS F_S (indFreeActWord BS F_S X) w)

lemma indFreeAct_ofS (X : DifferentialGradedModule.{0, 0, 0} S) (a : S.A) (x : X.M) :
    indFreeAct BS F_S X (freeExtOfS BS F_S a) x = (op a • x, 0) := by
  refine BS.linear_ext
    (f := { toFun := fun c ↦ freeExtLiftWord BS F_S (indFreeActWord BS F_S X) (freeExtOfS BS F_S c) x
            map_add' := fun c₁ c₂ ↦ by rw [map_add, map_add, LinearMap.add_apply]
            map_smul' := fun r c ↦ by rw [map_smul, map_smul, LinearMap.smul_apply]; rfl })
    (g := { toFun := fun c ↦ (op c • x, 0)
            map_add' := fun _ _ ↦ Prod.ext
              (by change op (_ + _) • x = op _ • x + op _ • x; rw [MulOpposite.op_add, add_smul])
              (by change (0 : _) = 0 + 0; exact (add_zero _).symm)
            map_smul' := fun r _ ↦ Prod.ext
              (by change op (r • _) • x = r • op _ • x; rw [op_smul, smul_assoc])
              (by change (0 : _) = r • 0; exact (smul_zero _).symm) })
    (fun b ↦ by
      change freeExtLiftWord BS F_S (indFreeActWord BS F_S X) (freeExtOfS BS F_S (BS.basis b)) x =
        (op (BS.basis b) • x, 0)
      rw [freeExtOfS_basis (F := F_S) b, freeExtLiftWord_ofWord]; rfl) a

lemma indFreeAct_consS (X : DifferentialGradedModule.{0, 0, 0} S) (i : ι) (a : S.A)
    (y : (freeExtDGA BS F_S).A) (x : X.M) :
    indFreeAct BS F_S X (freeExtConsS BS F_S i a y) x =
      (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i
        ⟨op (a * BS.idem (F_S.vL i)) • x, by
          change op _ • op _ • x = _; rw [← mul_smul, ← op_mul, mul_assoc, BS.idem_self]⟩
        ⟨(freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vR i)) * y, by
          change _ * (_ * _) = _; rw [← mul_assoc, ← map_mul, BS.idem_self]⟩) := by
  let y_elem : (freeExtDGA BS F_S).A →
      ((idemRightProj (freeExtDGA BS F_S) ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vR i)))
        ((freeExtIncl BS F_S).map_grading 0 _ (BS.idem_mem _))
        (((freeExtIncl BS F_S).map_d _).symm.trans (by rw [BS.idem_d, map_zero]))).shift (-F_S.K.deg i)).M :=
    fun z ↦ ⟨(freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vR i)) * z, by
      change _ * (_ * _) = _; rw [← mul_assoc, ← map_mul, BS.idem_self]⟩
  refine freeExtCarrier_induction (B := BS) (F := F_S) y
    (by
      have hy0 : y_elem 0 = 0 := Subtype.ext (mul_zero _)
      change indFreeAct BS F_S X (freeExtConsS BS F_S i a 0) x =
        (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i _ (y_elem 0))
      rw [map_zero, map_zero, LinearMap.zero_apply, hy0]
      exact Prod.ext rfl (by
        dsimp only [teSingle]; rw [TensorProduct.tmul_zero, Pi.single_zero]; rfl))
    (fun y₁ y₂ h1 h2 ↦ by
      have hy : y_elem ((y₁ + y₂ : ExtCarrier BS F_S) : (freeExtDGA BS F_S).A) = y_elem y₁ + y_elem y₂ :=
        Subtype.ext (mul_add _ _ _)
      rw [map_add, show ((freeExtConsS BS F_S i a y₁ + freeExtConsS BS F_S i a y₂ : ExtCarrier BS F_S) :
          (freeExtDGA BS F_S).A) = (freeExtConsS BS F_S i a y₁ : (freeExtDGA BS F_S).A) +
          freeExtConsS BS F_S i a y₂ from rfl, map_add, LinearMap.add_apply, h1, h2]
      exact Prod.ext (add_zero (0 : X.M)) (by
        change teSingle _ _ _ _ _ _ i _ (y_elem y₁) + teSingle _ _ _ _ _ _ i _ (y_elem y₂) =
          teSingle _ _ _ _ _ _ i _ (y_elem ((y₁ + y₂ : ExtCarrier BS F_S) : (freeExtDGA BS F_S).A))
        rw [hy]; dsimp only [teSingle]; rw [TensorProduct.tmul_add, Pi.single_add]))
    (fun r y₁ h ↦ by
      have hy : y_elem ((r • y₁ : ExtCarrier BS F_S) : (freeExtDGA BS F_S).A) = r • y_elem y₁ :=
        Subtype.ext (mul_smul_comm _ _ _)
      rw [map_smul, show ((r • freeExtConsS BS F_S i a y₁ : ExtCarrier BS F_S) :
          (freeExtDGA BS F_S).A) = r • (freeExtConsS BS F_S i a y₁ : (freeExtDGA BS F_S).A) from rfl,
        map_smul, LinearMap.smul_apply, h]
      exact Prod.ext (smul_zero r) (by
        change r • teSingle _ _ _ _ _ _ i _ (y_elem y₁) =
          teSingle _ _ _ _ _ _ i _ (y_elem ((r • y₁ : ExtCarrier BS F_S) : (freeExtDGA BS F_S).A))
        rw [hy]; dsimp only [teSingle]; rw [TensorProduct.tmul_smul, Pi.single_smul]))
    (fun w ↦ by
      rcases w with ⟨u, v, rest⟩
      refine BS.linear_ext
        (f := { toFun := fun c ↦ indFreeAct BS F_S X (freeExtConsS BS F_S i c (freeExtOfWord BS F_S ⟨u, v, rest⟩)) x
                map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]
                map_smul' := fun r _ ↦ by simp only [map_smul, LinearMap.smul_apply]; rfl })
        (g := { toFun := fun c ↦ (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i
                  ⟨op (c * BS.idem (F_S.vL i)) • x, by
                    change op _ • op _ • x = _; rw [← mul_smul, ← op_mul, mul_assoc, BS.idem_self]⟩
                  (y_elem (freeExtOfWord BS F_S ⟨u, v, rest⟩)))
                map_add' := fun c₁ c₂ ↦ Prod.ext (add_zero _).symm (by
                  change teSingle _ _ _ _ _ _ i _ _ = teSingle _ _ _ _ _ _ i _ _ + teSingle _ _ _ _ _ _ i _ _
                  dsimp only [teSingle]; rw [← Pi.single_add, ← TensorProduct.add_tmul]
                  exact congrArg (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i)
                    (congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
                      change op ((c₁ + c₂) * _) • x = op _ • x + op _ • x
                      rw [add_mul, MulOpposite.op_add, add_smul]))))
                map_smul' := fun r c ↦ Prod.ext (smul_zero _).symm (by
                  change teSingle _ _ _ _ _ _ i _ _ = r • teSingle _ _ _ _ _ _ i _ _
                  dsimp only [teSingle]; rw [← Pi.single_smul, TensorProduct.smul_tmul']
                  exact congrArg (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i)
                    (congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
                      change op ((r • c) * _) • x = r • op _ • x
                      rw [smul_mul_assoc, op_smul, smul_assoc])))) })
        (fun b ↦ by
          change indFreeAct BS F_S X (freeExtConsS BS F_S i (BS.basis b) (freeExtOfWord BS F_S ⟨u, v, rest⟩)) x = _
          rw [freeExtConsS_basis_ofWord, freeExtConsSingle]
          split_ifs with hb hu
          · subst hu; rw [indFreeAct_ofWord, indFreeActWord]
            refine Prod.ext rfl (congrArg (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i) ?_)
            exact congrArg₂ (· ⊗ₜ[R] ·)
              (Subtype.ext (by change op (BS.basis b) • x = op (BS.basis b * BS.idem (F_S.vL i)) • x
                               rw [BS.basis_mul_idem, if_pos hb]))
              (Subtype.ext (freeExtOfWord_idem_left BS F_S ⟨F_S.vR i, v, rest⟩ rfl).symm)
          · have hy0 : y_elem (freeExtOfWord BS F_S ⟨u, v, rest⟩) = 0 := Subtype.ext (by
              letI := freeExtRing BS F_S
              change freeExtOfS BS F_S (BS.idem (F_S.vR i)) * freeExtOfWord BS F_S ⟨u, v, rest⟩ = 0
              rw [freeExtOfS_mul_eq, freeExtMulLeftS_idem_ofWord, if_neg (Ne.symm hu)])
            simp only [map_zero, LinearMap.zero_apply, hy0, teSingle, TensorProduct.tmul_zero, Pi.single_zero]; rfl
          · have hm0 : (⟨op (BS.basis b * BS.idem (F_S.vL i)) • x, by
                change op _ • op _ • x = _; rw [← mul_smul, ← op_mul, mul_assoc, BS.idem_self]⟩ :
                (idemCorner X (BS.idem (F_S.vL i)) (BS.idem_mem _) (BS.idem_d _)).M) = 0 :=
              Subtype.ext (by
                change op (BS.basis b * BS.idem (F_S.vL i)) • x = 0
                rw [BS.basis_mul_idem, if_neg hb, MulOpposite.op_zero, zero_smul])
            simp only [map_zero, LinearMap.zero_apply]
            exact Prod.ext rfl (by
              change 0 = Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S (freeExtIncl BS F_S) X k).M) i
                (⟨op (BS.basis b * BS.idem (F_S.vL i)) • x, _⟩ ⊗ₜ[R] _)
              rw [hm0, TensorProduct.zero_tmul, Pi.single_zero])) a)

lemma indFreeAct_mulLeftS (X : DifferentialGradedModule.{0, 0, 0} S) (a : S.A)
    (u : (freeExtDGA BS F_S).A) (x : X.M) :
    indFreeAct BS F_S X (freeExtMulLeftS BS F_S a u) x = indFreeAct BS F_S X u (op a • x) := by
  refine freeExtCarrier_induction (B := BS) (F := F_S) u
    (by simp) (fun _ _ h1 h2 ↦ by simp only [map_add, LinearMap.add_apply, h1, h2])
    (fun r _ h ↦ by simp only [map_smul, LinearMap.smul_apply, h]) fun w ↦ ?_
  rcases w with ⟨u', v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
  · rw [freeExtMulLeftS_base, indFreeAct_ofS, indFreeAct_ofWord, indFreeActWord]
    exact Prod.ext (by change op (a * BS.basis b) • x = op (BS.basis b) • op a • x; rw [op_mul, mul_smul]) rfl
  · rw [freeExtMulLeftS_cons, indFreeAct_consS, freeExtOfWord_cons_eq, indFreeAct_consS]
    refine Prod.ext rfl (congrArg (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i)
      (congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
        change op (a * BS.basis b * BS.idem (F_S.vL i)) • x =
          op (BS.basis b * BS.idem (F_S.vL i)) • op a • x
        rw [mul_assoc, op_mul, mul_smul]))))

lemma indFreeAct_gen_mul (X : DifferentialGradedModule.{0, 0, 0} S) (i : ι) (m y) :
    indFreeAct BS F_S X (freeExtGen BS F_S i * y.1) m.1 =
      (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i m y) := by
  have hmul : freeExtGen BS F_S i * y.1 = freeExtConsS BS F_S i 1 y.1 := by
    letI := freeExtRing BS F_S; exact freeExtOfGen_mul_eq BS F_S i y.1
  rw [hmul, indFreeAct_consS]
  exact Prod.ext rfl (congrArg (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i)
    (congrArg₂ (· ⊗ₜ[R] ·) (Subtype.ext (by change op (1 * _) • m.1 = m.1; rw [one_mul, m.2]))
      (Subtype.ext y.2)))

lemma indFreeAct_mul (X : DifferentialGradedModule.{0, 0, 0} S)
    (u v : (freeExtDGA BS F_S).A) (x : X.M) :
    indFreeAct BS F_S X (u * v) x =
      indFreeAct BS F_S X v (indFreeAct BS F_S X u x).1 +
        (0, op v • (indFreeAct BS F_S X u x).2) := by
  refine freeExtCarrier_induction (B := BS) (F := F_S) (P := fun z ↦
      indFreeAct BS F_S X ((show (freeExtDGA BS F_S).A from z) * v) x =
        indFreeAct BS F_S X v (indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from z) x).1 +
          (0, op v • (indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from z) x).2)) u
    (by
      change indFreeAct BS F_S X ((0 : (freeExtDGA BS F_S).A) * v) x = _
      rw [zero_mul, map_zero, LinearMap.zero_apply, Prod.fst_zero, Prod.snd_zero, map_zero, smul_zero]
      exact Prod.ext (add_zero _).symm (add_zero _).symm)
    (fun u₁ u₂ h1 h2 ↦ by
      have ha : (show (freeExtDGA BS F_S).A from u₁ + u₂) =
          (show (freeExtDGA BS F_S).A from u₁) + (show (freeExtDGA BS F_S).A from u₂) := rfl
      rw [ha, add_mul, map_add, LinearMap.add_apply, h1, h2]
      exact Prod.ext
        (by
          have ha' : indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from u₁ + u₂) x =
              indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from u₁) x +
              indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from u₂) x := by
            rw [ha, map_add, LinearMap.add_apply]
          have hfa : ∀ (a b : X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M),
              (a + b).1 = a.1 + b.1 := fun _ _ ↦ rfl
          simp only [ha', hfa, LinearMap.add_apply, map_add, add_zero])
        (by
          have ha' : indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from u₁ + u₂) x =
              indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from u₁) x +
              indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from u₂) x := by
            rw [ha, map_add, LinearMap.add_apply]
          have hfa : ∀ (a b : X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M),
              (a + b).1 = a.1 + b.1 := fun _ _ ↦ rfl
          have hsa : ∀ (a b : X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M),
              (a + b).2 = a.2 + b.2 := fun _ _ ↦ rfl
          simp only [ha', hfa, hsa, LinearMap.add_apply, map_add, smul_add]; abel))
    (fun r u₁ h ↦ by
      have hs : (show (freeExtDGA BS F_S).A from r • u₁) =
          r • (show (freeExtDGA BS F_S).A from u₁) := rfl
      rw [hs, smul_mul_assoc, map_smul, LinearMap.smul_apply, h]
      exact Prod.ext
        (by
          have hs' : indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from r • u₁) x =
              r • indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from u₁) x := by
            rw [hs, map_smul, LinearMap.smul_apply]
          have hfs : ∀ (c : R) (a : X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M),
              (c • a).1 = c • a.1 := fun _ _ ↦ rfl
          have hfa : ∀ (a b : X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M),
              (a + b).1 = a.1 + b.1 := fun _ _ ↦ rfl
          simp only [hs', hfs, hfa, LinearMap.smul_apply, map_smul, smul_add, smul_zero, add_zero])
        (by
          have hs' : indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from r • u₁) x =
              r • indFreeAct BS F_S X (show (freeExtDGA BS F_S).A from u₁) x := by
            rw [hs, map_smul, LinearMap.smul_apply]
          have hfs : ∀ (c : R) (a : X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M),
              (c • a).1 = c • a.1 := fun _ _ ↦ rfl
          have hss : ∀ (c : R) (a : X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M),
              (c • a).2 = c • a.2 := fun _ _ ↦ rfl
          have hsa : ∀ (a b : X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M),
              (a + b).2 = a.2 + b.2 := fun _ _ ↦ rfl
          simp only [hs', hfs, hss, hsa, LinearMap.smul_apply, map_smul, smul_add, smul_comm (op v)]))
    fun w ↦ ?_
  rcases w with ⟨u', v', ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
  · have hm : (show (freeExtDGA BS F_S).A from freeExtOfWord BS F_S ⟨BS.bLeft b, BS.bRight b, .base b⟩) * v =
        freeExtMulLeftS BS F_S (BS.basis b) v := by
      letI := freeExtRing BS F_S
      change freeExtOfWord BS F_S ⟨BS.bLeft b, BS.bRight b, .base b⟩ * (show ExtCarrier BS F_S from v) = _
      rw [← freeExtOfS_basis (F := F_S) b, freeExtOfS_mul_eq]
    rw [hm, indFreeAct_mulLeftS, indFreeAct_ofWord, indFreeActWord]
    exact Prod.ext (add_zero _).symm (by simp [smul_zero])
  · have hm : (show (freeExtDGA BS F_S).A from freeExtOfWord BS F_S ⟨BS.bLeft b, v', .cons b i hb rest⟩) * v =
        freeExtConsS BS F_S i (BS.basis b)
          ((show (freeExtDGA BS F_S).A from freeExtOfWord BS F_S ⟨F_S.vR i, v', rest⟩) * v) := by
      letI := freeExtRing BS F_S
      change freeExtOfWord BS F_S _ * (show ExtCarrier BS F_S from v) =
        freeExtConsS BS F_S i (BS.basis b) (freeExtOfWord BS F_S _ * (show ExtCarrier BS F_S from v))
      rw [freeExtOfWord_cons_eq, freeExtConsS_eq_mul, freeExtConsS_eq_mul, mul_assoc]
    rw [hm, indFreeAct_consS, freeExtOfWord_cons_eq, indFreeAct_consS, map_zero, zero_add]
    refine Prod.ext rfl (funext fun j ↦ ?_)
    change Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S (freeExtIncl BS F_S) X k).M) i _ j =
      op v • Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S (freeExtIncl BS F_S) X k).M) i _ j
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same, Pi.single_eq_same]
      refine Eq.trans (congrArg (_ ⊗ₜ[R] ·) (Subtype.ext (mul_assoc _ _ _).symm))
        (extG_op_smul_tmul _ _ v _ _).symm
    · simp [Pi.single_eq_of_ne h]

lemma indFreeAct_mem (X : DifferentialGradedModule.{0, 0, 0} S) {p q : ℤ} {x : X.M}
    {u : (freeExtDGA BS F_S).A} (hx : x ∈ X.grading p) (hu : u ∈ (freeExtDGA BS F_S).grading q) :
    indFreeAct BS F_S X u x ∈
      (X.grading (p + q)).prod
        ((twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).grading (p + q)) := by
  let u0 : ExtCarrier BS F_S := u
  change indFreeAct BS F_S X u0 x ∈ _
  rw [← Finsupp.sum_single u0, Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun w hw ↦ ?_
  have hwd : w.2.2.deg = q := hu w hw
  rw [show Finsupp.single w (u0 w) = u0 w • freeExtOfWord BS F_S w by simp [freeExtOfWord],
    map_smul, LinearMap.smul_apply, indFreeAct_ofWord]
  refine Submodule.smul_mem _ _ ?_
  rcases w with ⟨u', v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
  · exact ⟨X.mem_grading_congr (by simp [ExtWord.deg] at hwd; omega)
      (X.smul_mem p _ x _ hx (BS.basis_mem b)), Submodule.zero_mem _⟩
  · refine ⟨Submodule.zero_mem _, fun j ↦ ?_⟩
    change Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i _ j ∈ _
    by_cases h : j = i
    · subst h; rw [Pi.single_eq_same]
      exact Submodule.subset_span ⟨p + BS.bDeg b, rest.deg + F_S.K.deg j, _, _,
        X.smul_mem p _ x _ hx (BS.basis_mem b),
        (show freeExtOfWord BS F_S ⟨F_S.vR j, v, rest⟩ ∈
            (freeExtDGA BS F_S).grading (rest.deg + F_S.K.deg j + -F_S.K.deg j) from
          (show rest.deg = rest.deg + F_S.K.deg j + -F_S.K.deg j by omega) ▸
            freeExtOfWord_mem ⟨F_S.vR j, v, rest⟩),
        by simp [ExtWord.deg] at hwd; omega, rfl⟩
    · simp [Pi.single_eq_of_ne h]

/-- The `ω`-twist map `(X ⊗_S K_S ⊗_S T) →ₗ[R] X × (X ⊗_S K_S ⊗_S T)`. -/
def indFreeOmegaCell (X : DifferentialGradedModule.{0, 0, 0} S) (i : ι) :
    (teCell BS.idem_mem BS.idem_d F_S (freeExtIncl BS F_S) X i).M →ₗ[R]
      X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M :=
  TensorProduct.lift (LinearMap.mk₂ R
    (fun m y ↦ indFreeAct BS F_S X y.1 (op (F_S.ω i) • fdParity X m.1))
    (fun m₁ m₂ y ↦ by
      change indFreeAct BS F_S X y.1 (op (F_S.ω i) • fdParity X (m₁.1 + m₂.1)) = _
      rw [map_add, smul_add, map_add])
    (fun r m y ↦ by
      change indFreeAct BS F_S X y.1 (op (F_S.ω i) • fdParity X (r • m.1)) =
        r • indFreeAct BS F_S X y.1 (op (F_S.ω i) • fdParity X m.1)
      rw [map_smul (fdParity X), smul_comm (op (F_S.ω i)) r, map_smul (indFreeAct BS F_S X y.1)])
    (fun m y₁ y₂ ↦ by
      change indFreeAct BS F_S X (y₁.1 + y₂.1) (op (F_S.ω i) • fdParity X m.1) = _
      rw [map_add, LinearMap.add_apply])
    (fun r m y ↦ by
      change indFreeAct BS F_S X (r • y.1) (op (F_S.ω i) • fdParity X m.1) =
        r • indFreeAct BS F_S X y.1 (op (F_S.ω i) • fdParity X m.1)
      rw [map_smul (indFreeAct BS F_S X), LinearMap.smul_apply]))

def indFreeOmega (X : DifferentialGradedModule.{0, 0, 0} S) :
    (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M →ₗ[R]
      X.M × (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X).M where
  toFun t := ∑ i, indFreeOmegaCell BS F_S X i (t i)
  map_add' t₁ t₂ := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ map_add _ _ _
  map_smul' r t := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul (indFreeOmegaCell BS F_S X i) r (t i)

lemma indFreeOmega_single (X : DifferentialGradedModule.{0, 0, 0} S) (i : ι) (m y) :
    indFreeOmega BS F_S X
      (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i m y) =
      indFreeAct BS F_S X y.1 (op (F_S.ω i) • fdParity X m.1) := by
  change ∑ j, indFreeOmegaCell BS F_S X j
    (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i (m ⊗ₜ[R] y) j) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]; rfl
  · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
  · simp

set_option maxHeartbeats 800000 in
/-- Quotient-free induced module `X ⊗_S T = X × (X ⊗_S K_S ⊗_S T)` over `freeExtDGA BS F_S`. -/
def indFreeMod (X : DifferentialGradedModule.{0, 0, 0} S) :
    DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S) :=
  let T := freeExtDGA BS F_S
  let ιS := freeExtIncl BS F_S
  let KT := twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S ιS X
  let act := indFreeAct BS F_S X
  let Ω := indFreeOmega BS F_S X
  letI instSMul : SMul T.Aᵐᵒᵖ (X.M × KT.M) :=
    ⟨fun u z ↦ act u.unop z.1 + (0, u • z.2)⟩
  letI instMod : Module T.Aᵐᵒᵖ (X.M × KT.M) :=
    { one_smul := fun ⟨x, t⟩ ↦ by
        have h1 : act 1 x = (x, 0) := by
          have : (1 : T.A) = freeExtOfS BS F_S 1 := (map_one ιS.toAlgebraHom).symm
          rw [this]; exact (indFreeAct_ofS BS F_S X 1 x).trans (by rw [op_one, one_smul])
        change act 1 x + (0, (1 : T.Aᵐᵒᵖ) • t) = (x, t)
        rw [h1, one_smul]; exact Prod.ext (add_zero x) (zero_add t)
      mul_smul := fun ⟨v⟩ ⟨u⟩ ⟨x, t⟩ ↦ by
        change act (u * v) x + (0, (op v * op u) • t) =
          act v (act u x + (0, op u • t)).1 + (0, op v • (act u x + (0, op u • t)).2)
        rw [indFreeAct_mul, Prod.fst_add, Prod.snd_add, add_zero, smul_add, mul_smul]
        exact Prod.ext (by dsimp only [act]; simp) (by dsimp only [act]; simp; abel)
      smul_zero := fun ⟨u⟩ ↦ by
        change act u 0 + (0, op u • (0 : KT.M)) = 0
        rw [map_zero, smul_zero]; exact Prod.ext (add_zero _) (add_zero _)
      smul_add := fun ⟨u⟩ ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ↦ by
        change act u (x₁ + x₂) + (0, op u • (t₁ + t₂)) =
          (act u x₁ + (0, op u • t₁)) + (act u x₂ + (0, op u • t₂))
        rw [map_add, smul_add]; exact Prod.ext (by simp) (by simp; abel)
      add_smul := fun ⟨u₁⟩ ⟨u₂⟩ ⟨x, t⟩ ↦ by
        change act (u₁ + u₂) x + (0, (op u₁ + op u₂) • t) =
          (act u₁ x + (0, op u₁ • t)) + (act u₂ x + (0, op u₂ • t))
        rw [map_add, LinearMap.add_apply, add_smul]; exact Prod.ext (by simp) (by simp; abel)
      zero_smul := fun ⟨x, t⟩ ↦ by
        change act 0 x + (0, (0 : T.Aᵐᵒᵖ) • t) = 0
        rw [map_zero, LinearMap.zero_apply, zero_smul]; exact Prod.ext (add_zero _) (add_zero _) }
  letI instTower : IsScalarTower R T.Aᵐᵒᵖ (X.M × KT.M) :=
    ⟨fun r ⟨u⟩ ⟨x, t⟩ ↦ by
      change act (r • u) x + (0, (r • op u) • t) = r • (act u x + (0, op u • t))
      rw [map_smul, LinearMap.smul_apply, smul_assoc]; exact Prod.ext (by simp) (by simp)⟩
  let dIF : (X.M × KT.M) →ₗ[R] (X.M × KT.M) :=
    { toFun := fun ⟨x, t⟩ ↦ (X.d x, KT.d t) + Ω t
      map_add' := fun ⟨x₁, t₁⟩ ⟨x₂, t₂⟩ ↦ by
        simp only [map_add]; exact Prod.ext (by simp; abel) (by simp; abel)
      map_smul' := fun r ⟨x, t⟩ ↦ by
        simp only [RingHom.id_apply, map_smul]; exact Prod.ext (by simp [smul_add]) (by simp [smul_add]) }
  have hd_act : ∀ (u : T.A) {p : ℤ} {x : X.M}, x ∈ X.grading p →
      dIF (act u x) = act u (X.d x) + (p.negOnePow : ℤ) • act (T.d u) x := by
    intro u p x
    refine freeExtCarrier_induction (B := BS) (F := F_S) u
      (fun _ ↦ by
        change dIF (act 0 _) = act 0 _ + _ • act (T.d 0) _
        simp)
      (fun u₁ u₂ h1 h2 hx ↦ by
        have ha : ((u₁ + u₂ : ExtCarrier BS F_S) : T.A) = u₁ + u₂ := rfl
        rw [ha]; simp only [map_add, LinearMap.add_apply, smul_add, h1 hx, h2 hx]
        exact Prod.ext (by simp; abel) (by simp; abel))
      (fun r u₁ h hx ↦ by
        have hs : ((r • u₁ : ExtCarrier BS F_S) : T.A) = r • u₁ := rfl
        rw [hs]; simp only [map_smul, LinearMap.smul_apply, smul_comm (_ : ℤ) r, h hx, smul_add])
      fun w hx ↦ ?_
    rcases w with ⟨u', v, ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
    · have h0 : (freeExtOfWord BS F_S ⟨BS.bLeft b, BS.bRight b, .base b⟩ : T.A) =
          freeExtOfS BS F_S (BS.basis b) := (freeExtOfS_basis (F := F_S) b).symm
      rw [h0, show T.d (freeExtOfS BS F_S (BS.basis b)) = freeExtOfS BS F_S (S.d (BS.basis b)) from
          freeExtD_ofS BS F_S (BS.basis b),
        indFreeAct_ofS, indFreeAct_ofS, indFreeAct_ofS]
      change (X.d (op (BS.basis b) • x), KT.d 0) + Ω 0 =
        (op (BS.basis b) • X.d x, 0) + (p.negOnePow : ℤ) • (op (S.d (BS.basis b)) • x, 0)
      rw [map_zero, map_zero, add_zero, X.leibniz p _ x _ hx (BS.basis_mem b)]
      exact Prod.ext rfl (by simp)
    · let a := BS.basis b
      let y : T.A := freeExtOfWord BS F_S ⟨F_S.vR i, v, rest⟩
      have h0 : (freeExtOfWord BS F_S ⟨BS.bLeft b, v, .cons b i hb rest⟩ : T.A) =
          freeExtConsS BS F_S i a y := freeExtOfWord_cons_eq b i hb rest
      let mv : (idemCorner X (BS.idem (F_S.vL i)) (BS.idem_mem _) (BS.idem_d _)).M :=
        ⟨op (a * BS.idem (F_S.vL i)) • x, by
          change op _ • op _ • x = _; rw [← mul_smul, ← op_mul, mul_assoc, BS.idem_self]⟩
      have hmv : mv ∈ (idemCorner X (BS.idem (F_S.vL i)) (BS.idem_mem _) (BS.idem_d _)).grading (p + BS.bDeg b) :=
        X.mem_grading_congr (by omega)
          (X.smul_mem p _ x _ hx (SetLike.mul_mem_graded (BS.basis_mem b) (BS.idem_mem _)))
      let yv : ((idemRightProj T (ιS.toAlgebraHom (BS.idem (F_S.vR i))) (ιS.map_grading 0 _ (BS.idem_mem _))
          ((ιS.map_d _).symm.trans (by rw [BS.idem_d, map_zero]))).shift (-F_S.K.deg i)).M :=
        ⟨ιS.toAlgebraHom (BS.idem (F_S.vR i)) * y, by
          change _ * (_ * _) = _; rw [← mul_assoc, ← map_mul, BS.idem_self]⟩
      have hyv_eq : yv.1 = y := freeExtOfWord_idem_left BS F_S ⟨F_S.vR i, v, rest⟩ rfl
      have hdu : T.d (freeExtConsS BS F_S i a y) =
          (show T.A from freeExtConsS BS F_S i (S.d a) y) +
          ((BS.bDeg b).negOnePow : ℤ) • (ιS.toAlgebraHom a * (show T.A from freeExtGenBoundary BS F_S i) * y) +
          ((BS.bDeg b + F_S.K.deg i).negOnePow : ℤ) • (show T.A from freeExtConsS BS F_S i a (T.d y)) :=
        freeExtD_consS BS F_S (BS.basis_mem b) i y
      have hbd : act (ιS.toAlgebraHom a * (show T.A from freeExtGenBoundary BS F_S i) * y) x =
          act y (op (F_S.ω i) • mv.1) +
          (0, fun j ↦ ∑ l, if l = i then
            ((p + BS.bDeg b).negOnePow : ℤ) •
              teDelta BS.idem_mem BS.idem_d BS.idem_self F_S ιS X j i (F_S.K.δ j i) (mv ⊗ₜ[R] yv) else 0) := by
        have hgb : freeExtGenBoundary BS F_S i =
            ιS.toAlgebraHom (F_S.ω i) +
            ∑ j, envActAlong S ιS.toAlgebraHom (F_S.K.deg j) (freeExtGen BS F_S j) (F_S.K.δ j i) := rfl
        rw [hgb, mul_add, add_mul, map_add, LinearMap.add_apply, Finset.mul_sum, Finset.sum_mul,
          map_sum, LinearMap.sum_apply]
        congr 1
        · have hm : ιS.toAlgebraHom a * ιS.toAlgebraHom (F_S.ω i) * y =
              freeExtMulLeftS BS F_S (a * F_S.ω i) y := by
            letI := freeExtRing BS F_S
            rw [← map_mul]; exact freeExtOfS_mul_eq BS F_S (a * F_S.ω i) y
          rw [hm, indFreeAct_mulLeftS]
          refine congrArg (act y) ?_
          change op (a * F_S.ω i) • x = op (F_S.ω i) • op (a * BS.idem (F_S.vL i)) • x
          rw [← mul_smul, ← op_mul, mul_assoc, F_S.ω_left]
        · have hterm : ∀ j (z : (Env.E S).A),
              act (ιS.toAlgebraHom a * envActAlong S ιS.toAlgebraHom (F_S.K.deg j) (freeExtGen BS F_S j) z * y) x =
              (0, Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) j
                (((p + BS.bDeg b).negOnePow : ℤ) •
                  teDelta BS.idem_mem BS.idem_d BS.idem_self F_S ιS X j i z (mv ⊗ₜ[R] yv))) := by
            intro j z
            induction z using Env.induction_pt S with
            | h0 => simp [teDelta, Pi.single_zero]; rfl
            | hadd _ _ h1 h2 =>
              simp only [teDelta, map_add, mul_add, add_mul, LinearMap.add_apply, LinearMap.add_comp,
                smul_add, Pi.single_add] at *
              rw [h1, h2]; exact Prod.ext (add_zero (0 : X.M)) rfl
            | hpt c _ r s hc _ =>
              rw [envActAlong_pt_of_mem S ιS.toAlgebraHom _ _ hc s, mul_smul_comm, smul_mul_assoc,
                map_zsmul, LinearMap.smul_apply]
              have hm : ιS.toAlgebraHom a * (ιS.toAlgebraHom r * freeExtGen BS F_S j * ιS.toAlgebraHom s) * y =
                  freeExtConsS BS F_S j (a * r) (ιS.toAlgebraHom s * y) := by
                letI := freeExtRing BS F_S
                have hcons : freeExtConsS BS F_S j (a * r) (ιS.toAlgebraHom s * y) =
                    freeExtOfS BS F_S (a * r) * freeExtOfGen BS F_S j * (show ExtCarrier BS F_S from ιS.toAlgebraHom s * y) :=
                  freeExtConsS_eq_mul BS F_S j (a * r) _
                have har : freeExtOfS BS F_S (a * r) = freeExtOfS BS F_S a * freeExtOfS BS F_S r :=
                  map_mul ιS.toAlgebraHom a r
                change freeExtOfS BS F_S a * (freeExtOfS BS F_S r * freeExtOfGen BS F_S j * freeExtOfS BS F_S s) *
                    (show ExtCarrier BS F_S from y) = _
                rw [hcons, har]
                simp only [mul_assoc]; rfl
              rw [hm, indFreeAct_consS]
              refine Prod.ext (smul_zero _) ?_
              change ((c * F_S.K.deg j).negOnePow : ℤ) • Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) j _ =
                Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) j _
              rw [← Pi.single_smul]
              refine congrArg (Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) j) ?_
              change ((c * F_S.K.deg j).negOnePow : ℤ) • (_ ⊗ₜ[R] _) =
                ((p + BS.bDeg b).negOnePow : ℤ) •
                  teDelta0 BS.idem_mem BS.idem_d BS.idem_self F_S ιS X j i (Env.pt S r s)
                    (fdParity _ mv ⊗ₜ[R] yv)
              rw [fdParity_of_mem _ hmv, ← TensorProduct.smul_tmul', map_zsmul, smul_smul,
                fte_negOnePow_sq, one_smul, teDelta0_pt]
              change ((c * F_S.K.deg j).negOnePow : ℤ) •
                  ((⟨op (a * r * BS.idem (F_S.vL j)) • x, _⟩ :
                    (idemCorner X (BS.idem (F_S.vL j)) (BS.idem_mem _) (BS.idem_d _)).M) ⊗ₜ[R] _) = _
              rw [TensorProduct.smul_tmul']
              refine congrArg₂ (· ⊗ₜ[R] ·) (Subtype.ext ?_) (Subtype.ext ?_)
              · change ((c * F_S.K.deg j).negOnePow : ℤ) • op (a * r * BS.idem (F_S.vL j)) • x =
                  op (Env.tw S (F_S.K.deg j) r * BS.idem (F_S.vL j)) • op (a * BS.idem (F_S.vL i)) • x
                rw [Env.tw_of_mem S _ hc, smul_mul_assoc,
                  show op (((c * F_S.K.deg j).negOnePow : ℤ) • (r * BS.idem (F_S.vL j))) =
                    ((c * F_S.K.deg j).negOnePow : ℤ) • op (r * BS.idem (F_S.vL j)) from rfl,
                  smul_assoc, ← mul_smul, ← op_mul, show a * BS.idem (F_S.vL i) = a from by
                    rw [BS.basis_mul_idem, if_pos hb], mul_assoc]
              · change ιS.toAlgebraHom (BS.idem (F_S.vR j)) * (ιS.toAlgebraHom s * y) =
                  ιS.toAlgebraHom (BS.idem (F_S.vR j) * s) * yv.1
                rw [map_mul, mul_assoc, hyv_eq]
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j _]
          refine Prod.ext (by rw [Prod.fst_sum]; exact Finset.sum_eq_zero fun _ _ ↦ rfl) ?_
          funext j
          change (∑ k, (0, Pi.single (M := fun l ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X l).M) k _)).2 j = _
          rw [Prod.snd_sum, Finset.sum_apply, Finset.sum_eq_single j]
          · change Pi.single (M := fun l ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X l).M) j _ j =
              ∑ l, if l = i then _ else 0
            rw [Pi.single_eq_same, Finset.sum_ite_eq']; simp
          · intro k _ hkj; exact Pi.single_eq_of_ne' hkj _
          · simp
      rw [h0, hdu, map_add, map_add, map_zsmul, map_zsmul, LinearMap.add_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.smul_apply,
        indFreeAct_consS, indFreeAct_consS, indFreeAct_consS, indFreeAct_consS, hbd]
      change (X.d 0, KT.d (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS X i mv yv)) +
        Ω (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS X i mv yv) = _
      rw [map_zero, show Ω (teSingle _ _ _ _ _ _ i mv yv) = act yv.1 (op (F_S.ω i) • fdParity X mv.1) from
          indFreeOmega_single BS F_S X i mv yv,
        hyv_eq, show fdParity X mv.1 = ((p + BS.bDeg b).negOnePow : ℤ) • mv.1 from fdParity_of_mem X hmv,
        smul_comm (op (F_S.ω i)), map_zsmul]
      refine Prod.ext ?_ ?_
      · have hf : ∀ (c : ℤ) (v : X.M × KT.M), (c • v).1 = c • v.1 := fun _ _ ↦ rfl
        simp only [Prod.fst_add, Prod.fst_zero, hf, smul_zero, zero_add, add_zero, smul_smul, ← fte_negOnePow_add]
      · funext j
        change ((teCell BS.idem_mem BS.idem_d F_S ιS X j).d
            (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i (mv ⊗ₜ[R] yv) j) +
          ∑ l, teDelta BS.idem_mem BS.idem_d BS.idem_self F_S ιS X j l (F_S.K.δ j l)
            (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i (mv ⊗ₜ[R] yv) l)) +
          ((p + BS.bDeg b).negOnePow : ℤ) • (act y (op (F_S.ω i) • mv.1)).2 j = _
        simp only [Prod.snd_add, Prod.snd_smul, Pi.add_apply, Pi.smul_apply, smul_add, Finset.smul_sum,
          smul_smul, ← fte_negOnePow_add]
        have hdel : (∑ l, teDelta BS.idem_mem BS.idem_d BS.idem_self F_S ιS X j l (F_S.K.δ j l)
              (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i (mv ⊗ₜ[R] yv) l)) =
            ∑ l, ((p + BS.bDeg b).negOnePow : ℤ) • if l = i then ((p + BS.bDeg b).negOnePow : ℤ) •
              teDelta BS.idem_mem BS.idem_d BS.idem_self F_S ιS X j i (F_S.K.δ j i) (mv ⊗ₜ[R] yv) else 0 := by
          rw [Finset.sum_eq_single i, Pi.single_eq_same, Finset.sum_eq_single i, if_pos rfl,
            smul_smul, fte_negOnePow_sq, one_smul]
          · intro l _ hli; rw [if_neg hli, smul_zero]
          · simp
          · intro l _ hli; rw [Pi.single_eq_of_ne hli, map_zero]
          · simp
        have hcell : (teCell BS.idem_mem BS.idem_d F_S ιS X j).d
              (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i (mv ⊗ₜ[R] yv) j) =
            Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i
              (⟨op (a * BS.idem (F_S.vL i)) • X.d x, by
                change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, BS.idem_self]⟩ ⊗ₜ[R] yv) j +
            ((p.negOnePow : ℤ) • Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i
              (⟨op (S.d a * BS.idem (F_S.vL i)) • x, by
                change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, BS.idem_self]⟩ ⊗ₜ[R] yv) j +
              ((p + (BS.bDeg b + F_S.K.deg i)).negOnePow : ℤ) •
                Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i
                  (mv ⊗ₜ[R] ⟨ιS.toAlgebraHom (BS.idem (F_S.vR i)) * T.d y, by
                    change _ * (_ * _) = _; rw [← mul_assoc, ← map_mul, BS.idem_self]⟩) j) := by
          by_cases h : j = i
          · subst h; rw [Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
            change (extG _ _).d (mv ⊗ₜ[R] yv) = _
            rw [extG_d_tmul _ _ hmv yv]
            have hdmv : (idemCorner X (BS.idem (F_S.vL j)) (BS.idem_mem _) (BS.idem_d _)).d mv =
                ⟨op (a * BS.idem (F_S.vL j)) • X.d x, by
                  change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, BS.idem_self]⟩ +
                (p.negOnePow : ℤ) • ⟨op (S.d a * BS.idem (F_S.vL j)) • x, by
                  change op _ • op _ • _ = _; rw [← mul_smul, ← op_mul, mul_assoc, BS.idem_self]⟩ :=
              Subtype.ext (by
                change X.d (op (a * BS.idem (F_S.vL j)) • x) = _
                rw [X.leibniz p _ x _ hx (SetLike.mul_mem_graded (BS.basis_mem b) (BS.idem_mem _)),
                  S.leibniz _ 0 _ _ (BS.basis_mem b) (BS.idem_mem _), BS.idem_d, mul_zero, smul_zero, add_zero]; rfl)
            have hdyv : ((idemRightProj T _ _ _).shift (-F_S.K.deg j)).d yv =
                ((F_S.K.deg j).negOnePow : ℤ) • ⟨ιS.toAlgebraHom (BS.idem (F_S.vR j)) * T.d y, by
                  change _ * (_ * _) = _; rw [← mul_assoc, ← map_mul, BS.idem_self]⟩ :=
              Subtype.ext (by
                change ((-F_S.K.deg j).negOnePow : ℤ) • T.d yv.1 =
                  ((F_S.K.deg j).negOnePow : ℤ) • (ιS.toAlgebraHom (BS.idem (F_S.vR j)) * T.d y)
                rw [fte_negOnePow_neg, hyv_eq]
                refine congrArg _ ?_
                have h0 : T.d (ιS.toAlgebraHom (BS.idem (F_S.vR j))) * y = 0 :=
                  (congrArg (· * y) ((ιS.map_d _).symm.trans (by rw [BS.idem_d, map_zero]))).trans (zero_mul _)
                have hlb := T.leibniz 0 rest.deg (ιS.toAlgebraHom (BS.idem (F_S.vR j))) y
                  (ιS.map_grading 0 _ (BS.idem_mem _)) (freeExtOfWord_mem _)
                calc T.d y = T.d (ιS.toAlgebraHom (BS.idem (F_S.vR j)) * y) := congrArg T.d hyv_eq.symm
                  _ = _ := by simpa [h0] using hlb)
            let YR := (idemRightProj T (ιS.toAlgebraHom (BS.idem (F_S.vR j)))
              (ιS.map_grading 0 _ (BS.idem_mem _))
              ((ιS.map_d _).symm.trans (by rw [BS.idem_d, map_zero]))).shift (-F_S.K.deg j)
            have hzL : ∀ (c : ℤ) (u : (idemCorner X (BS.idem (F_S.vL j)) (BS.idem_mem _) (BS.idem_d _)).M)
                (w : YR.M), (c • u) ⊗ₜ[R] w = c • (u ⊗ₜ[R] w) := fun c u w ↦ by
              rw [← Int.cast_smul_eq_zsmul R, TensorProduct.smul_tmul', Int.cast_smul_eq_zsmul]
            have hzR : ∀ (c : ℤ) (u : (idemCorner X (BS.idem (F_S.vL j)) (BS.idem_mem _) (BS.idem_d _)).M)
                (w : YR.M), u ⊗ₜ[R] (c • w) = c • (u ⊗ₜ[R] w) := fun c u w ↦ by
              rw [← Int.cast_smul_eq_zsmul R c w, TensorProduct.tmul_smul, Int.cast_smul_eq_zsmul]
            rw [hdmv, hdyv, TensorProduct.add_tmul, hzL, hzR]
            refine (add_assoc _ _ _).trans (congrArg _ (congrArg _ ?_))
            rw [smul_smul, ← fte_negOnePow_add, add_assoc]
          · simp [Pi.single_eq_of_ne h]
        have hs : ∀ (c : ℤ) (v : X.M × KT.M), (c • v).2 = c • v.2 := fun _ _ ↦ rfl
        have hp_add : ∀ (f g : KT.M), (f + g) j = f j + g j := fun _ _ ↦ rfl
        have hp_smul : ∀ (c : ℤ) (f : KT.M), (c • f) j = c • f j := fun _ _ ↦ rfl
        rw [hcell, hdel]
        simp only [hs, Prod.snd_add, hp_add, hp_smul, Pi.add_apply, Pi.smul_apply, smul_add,
          Finset.smul_sum, teSingle, add_assoc]; abel
  have hd_zero_single : ∀ i mv yv,
      dIF (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS X i mv yv) =
        dIF (act (freeExtGen BS F_S i * yv.1) mv.1) := fun i mv yv ↦
    congrArg dIF (indFreeAct_gen_mul BS F_S X i mv yv).symm
  have hd_sq : ∀ z : X.M × KT.M, dIF (dIF z) = 0 := by
    have hact_sq : ∀ (u : T.A) (x : X.M), dIF (dIF (act u x)) = 0 := fun u x ↦ by
      induction x using DirectSum.Decomposition.inductionOn X.grading with
      | zero => simp
      | add _ _ h1 h2 => simp only [map_add, h1, h2, add_zero]
      | @homogeneous p x =>
        rw [hd_act u x.2, map_add, map_zsmul, hd_act u (X.d_mem p x.1 x.2), hd_act (T.d u) x.2,
          show X.d (X.d x.1) = 0 from LinearMap.congr_fun X.d_comp_d x.1,
          show T.d (T.d u) = 0 from LinearMap.congr_fun T.d_comp_d u,
          map_zero, map_zero, LinearMap.zero_apply, smul_zero, zero_add, add_zero,
          fte_negOnePow_succ, neg_smul, neg_add_cancel]
    rintro ⟨x, t⟩
    rw [show (x, t) = (x, 0) + (0, t) from Prod.ext (add_zero _).symm (zero_add _).symm,
      map_add, map_add]
    have hx0 : dIF (dIF (x, 0)) = 0 := by
      have : (x, (0 : KT.M)) = act 1 x := by
        rw [show (1 : T.A) = freeExtOfS BS F_S 1 from (map_one ιS.toAlgebraHom).symm,
          indFreeAct_ofS, op_one, one_smul]
      rw [this]; exact hact_sq 1 x
    have ht0 : dIF (dIF (0, t)) = 0 := by
      induction t using te_induction BS.idem_mem BS.idem_d BS.idem_self F_S ιS X with
      | h0 => simp [show ((0 : X.M), (0 : KT.M)) = 0 from rfl]
      | hadd t₁ t₂ h1 h2 =>
        rw [show ((0, t₁ + t₂) : X.M × KT.M) = (0, t₁) + (0, t₂) from Prod.ext (add_zero _).symm rfl,
          map_add, map_add, h1, h2, add_zero]
      | hsingle i mv yv => rw [← indFreeAct_gen_mul]; exact hact_sq _ _
    rw [hx0, ht0, add_zero]
  have hd_mem : ∀ k (z : X.M × KT.M), z ∈ (X.grading k).prod (KT.grading k) →
      dIF z ∈ (X.grading (k + 1)).prod (KT.grading (k + 1)) := fun k ⟨x, t⟩ ⟨hx, ht⟩ ↦ by
    refine add_mem ⟨X.d_mem k x hx, KT.d_mem k t ht⟩ (Submodule.sum_mem _ fun i _ ↦ ?_)
    refine Submodule.span_induction (p := fun w _ ↦ indFreeOmegaCell BS F_S X i w ∈
        (X.grading (k + 1)).prod (KT.grading (k + 1)))
      ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
      (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
      (show t i ∈ dgExtGrading _ _ k from ht i)
    rintro _ ⟨a, b, mv, yv, hm, hy, hab, rfl⟩
    change act yv.1 (op (F_S.ω i) • fdParity X mv.1) ∈ (X.grading (k + 1)).prod (KT.grading (k + 1))
    have h1 := indFreeAct_mem BS F_S X (X.smul_mem a _ _ _ (fdParity_mem X hm) (F_S.ω_mem i)) hy
    exact ⟨X.mem_grading_congr (by omega) h1.1, KT.mem_grading_congr (by omega) h1.2⟩
  have hleib_act : ∀ (u v : T.A) (q r : ℤ) (hu : u ∈ T.grading q) (hv : v ∈ T.grading r)
      (p : ℤ) (x : X.M) (hx : x ∈ X.grading p),
      dIF (op v • act u x) = op v • dIF (act u x) + ((p + q).negOnePow : ℤ) • (op (T.d v) • act u x) := by
    intro u v q r hu hv p x hx
    have hsm : ∀ (a w : T.A) (z : X.M), op w • act a z = act (a * w) z :=
      fun a w z ↦ (indFreeAct_mul BS F_S X a w z).symm
    rw [hsm, hsm, hd_act (u * v) hx, T.leibniz q r u v hu hv, map_add, map_zsmul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_add, smul_smul, ← fte_negOnePow_add,
      hd_act u hx, smul_add, smul_comm (op v), hsm, hsm, add_assoc]
  have hint := prodDGGrading_isInternal X.grading KT.grading
  letI := hint.chooseDecomposition
  { M := X.M × KT.M
    grading := fun k ↦ (X.grading k).prod (KT.grading k)
    smul_mem := fun p q ⟨x, t⟩ u ⟨hx, ht⟩ hu ↦
      add_mem (indFreeAct_mem BS F_S X hx hu) ⟨Submodule.zero_mem _, KT.smul_mem p q t u ht hu⟩
    d := dIF
    d_comp_d := LinearMap.ext hd_sq
    d_mem := hd_mem
    leibniz := fun p q ⟨x, t⟩ v ⟨hx, ht⟩ hv ↦ by
      rw [show (x, t) = (x, 0) + (0, t) from Prod.ext (add_zero _).symm (zero_add _).symm,
        smul_add, map_add, map_add, smul_add, smul_add, smul_add]
      have hx0 : dIF (op v • (x, 0)) = op v • dIF (x, 0) + (p.negOnePow : ℤ) • (op (T.d v) • (x, 0)) := by
        have h1 : (x, (0 : KT.M)) = act 1 x := by
          rw [show (1 : T.A) = freeExtOfS BS F_S 1 from (map_one ιS.toAlgebraHom).symm,
            indFreeAct_ofS, op_one, one_smul]
        rw [h1]; simpa using hleib_act 1 v 0 q (SetLike.one_mem_graded T.grading) hv p x hx
      have ht0 : dIF (op v • (0, t)) = op v • dIF (0, t) + (p.negOnePow : ℤ) • (op (T.d v) • (0, t)) := by
        have ht_sum : t = ∑ i, Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) i (t i) :=
          (Finset.univ_sum_single t).symm
        rw [ht_sum]
        have hterm : ∀ i (z : (teCell BS.idem_mem BS.idem_d F_S ιS X i).M),
            z ∈ (teCell BS.idem_mem BS.idem_d F_S ιS X i).grading p →
            let s : KT.M := Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) i z
            dIF (op v • (0, s)) = op v • dIF (0, s) + (p.negOnePow : ℤ) • (op (T.d v) • (0, s)) := by
          intro i z hz
          refine Submodule.span_induction (p := fun z _ ↦
              let s : KT.M := Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) i z
              dIF (op v • (0, s)) = op v • dIF (0, s) + (p.negOnePow : ℤ) • (op (T.d v) • (0, s)))
            ?_ (by simp [show ((0 : X.M), (0 : KT.M)) = 0 from rfl])
            (fun z₁ z₂ _ _ h1 h2 ↦ by
              dsimp only at *
              let s₁ : KT.M := Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) i z₁
              let s₂ : KT.M := Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) i z₂
              rw [Pi.single_add, show ((0, s₁ + s₂) : X.M × KT.M) = (0, s₁) + (0, s₂) from
                Prod.ext (add_zero _).symm rfl]
              simp only [smul_add, map_add]
              calc _ = (op v • dIF (0, s₁) + (p.negOnePow : ℤ) • (op (T.d v) • (0, s₁))) +
                    (op v • dIF (0, s₂) + (p.negOnePow : ℤ) • (op (T.d v) • (0, s₂))) := by
                      rw [← h1, ← h2]
                _ = _ := by abel)
            (fun r z₁ _ h ↦ by
              dsimp only at *
              let s₁ : KT.M := Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S ιS X k).M) i z₁
              rw [Pi.single_smul, show ((0, r • s₁) : X.M × KT.M) = r • (0, s₁) from
                Prod.ext (smul_zero _).symm rfl, smul_comm (op v) r, LinearMap.map_smul dIF r,
                LinearMap.map_smul dIF r, smul_comm (op v) r, smul_comm (op (T.d v)) r,
                smul_comm (p.negOnePow : ℤ) r, ← smul_add, h])
            (show z ∈ dgExtGrading _ _ p from hz)
          rintro _ ⟨a, b, mv, yv, hm, hy, hab, rfl⟩
          dsimp only
          change dIF (op v • (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS X i mv yv)) =
            op v • dIF (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS X i mv yv) +
            (p.negOnePow : ℤ) • (op (T.d v) • (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS X i mv yv))
          have hgm : freeExtGen BS F_S i * yv.1 ∈ T.grading (F_S.K.deg i + (b + -F_S.K.deg i)) :=
            SetLike.mul_mem_graded (freeExtGen_mem BS F_S i) hy
          have hgen : ((0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS X i mv yv) : X.M × KT.M) =
              act (freeExtGen BS F_S i * yv.1) mv.1 := (indFreeAct_gen_mul BS F_S X i mv yv).symm
          rw [hgen]
          have := hleib_act (freeExtGen BS F_S i * yv.1) v _ q hgm hv a mv.1 hm
          rwa [show a + (F_S.K.deg i + (b + -F_S.K.deg i)) = p by omega] at this
        have hsum_pair : ∀ (s : Finset ι) (g : ι → KT.M),
            ((0, ∑ i ∈ s, g i) : X.M × KT.M) = ∑ i ∈ s, (0, g i) := fun s g ↦ by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; exact Prod.ext (add_zero _).symm rfl
        rw [hsum_pair]
        simp only [Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ hterm i (t i) (ht i)
      rw [hx0, ht0]; exact Prod.ext (by simp; abel) (by simp; abel) }

/-- Canonical unit `X ⟶ restrictScalars (freeExtIncl BS F_S) (indFreeMod BS F_S X)`. -/
def indFreeUnit (X : DifferentialGradedModule.{0, 0, 0} S) :
    X ⟶ restrictScalars (freeExtIncl BS F_S) (indFreeMod BS F_S X) where
  toFun := LinearMap.inl R X.M _
  map_smul x a := by
    change (op a • x, 0) = indFreeAct BS F_S X (freeExtOfS BS F_S a) x + (0, op _ • 0)
    rw [indFreeAct_ofS, smul_zero]; exact Prod.ext (add_zero _).symm (add_zero _).symm
  map_grading _ _ hx := ⟨hx, Submodule.zero_mem _⟩
  map_d := LinearMap.ext fun x ↦ by
    change (X.d x, 0) = (X.d x, (twistExtMod _ _ _ _ _ X).d 0) + indFreeOmega BS F_S X 0
    rw [map_zero, map_zero, add_zero]

lemma indFreeMod_zero_single (X : DifferentialGradedModule.{0, 0, 0} S) (i : ι) (m y) :
    ((0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i m y) :
      (indFreeMod BS F_S X).M) =
      (indFreeMod BS F_S X).rmodule.toSMul.smul
        (op ((freeExtGen BS F_S i : (freeExtDGA BS F_S).A) * y.1))
        ((m.1, 0) : (indFreeMod BS F_S X).M) := by
  let KT := twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X
  change ((0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i m y) : X.M × KT.M) =
    indFreeAct BS F_S X (freeExtGen BS F_S i * y.1) m.1 +
      ((0, op ((freeExtGen BS F_S i : (freeExtDGA BS F_S).A) * y.1) • (0 : KT.M)) : X.M × KT.M)
  rw [indFreeAct_gen_mul, smul_zero]; exact Prod.ext (add_zero _).symm (add_zero _).symm

/-- Universal `Tᵐᵒᵖ`-linear lift of an `Sᵐᵒᵖ`-linear map `g : X → N`. -/
def indFreeLiftLin {X : DifferentialGradedModule.{0, 0, 0} S}
    {N : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)} (g : X.M →ₗ[R] N.M) :
    (indFreeMod BS F_S X).M →ₗ[R] N.M :=
  g.comp (LinearMap.fst R _ _) +
    (teEval BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X
      (fun i ↦
        { toFun := fun x ↦ op (freeExtGen BS F_S i) • g x
          map_add' := fun _ _ ↦ by rw [map_add, smul_add]
          map_smul' := fun r _ ↦ by change op _ • g (r • _) = r • _; rw [map_smul, smul_comm] })).comp
      (LinearMap.snd R _ _)

lemma indFreeLiftLin_zero {X : DifferentialGradedModule.{0, 0, 0} S}
    {N : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)} (g : X.M →ₗ[R] N.M) (x : X.M) :
    indFreeLiftLin BS F_S g ((x, 0) : (indFreeMod BS F_S X).M) = g x := by
  let KT := twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X
  let ev : KT.M →ₗ[R] N.M := teEval BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X
    (fun i ↦
      { toFun := fun x ↦ op (freeExtGen BS F_S i) • g x
        map_add' := fun _ _ ↦ by rw [map_add, smul_add]
        map_smul' := fun r _ ↦ by change op _ • g (r • _) = r • _; rw [map_smul, smul_comm] })
  change g x + ev 0 = g x
  rw [map_zero, add_zero]

lemma indFreeLiftLin_smul {X : DifferentialGradedModule.{0, 0, 0} S}
    {N : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)} (g : X.M →ₗ[R] N.M)
    (hg_smul : ∀ (x : X.M) (a : S.A), g (op a • x) = op ((freeExtIncl BS F_S).toAlgebraHom a) • g x)
    (z : (indFreeMod BS F_S X).M) (u : (freeExtDGA BS F_S).A) :
    indFreeLiftLin BS F_S g (op u • z) = op u • indFreeLiftLin BS F_S g z := by
  have hact : ∀ (v : (freeExtDGA BS F_S).A) (x : X.M),
      indFreeLiftLin BS F_S g (indFreeAct BS F_S X v x) = op v • g x := fun v x ↦ by
    refine freeExtCarrier_induction (B := BS) (F := F_S) v
      (by simp) (fun _ _ h1 h2 ↦ by
        simp only [map_add, LinearMap.add_apply, h1, h2]
        exact (add_smul _ _ _).symm)
      (fun r _ h ↦ by
        simp only [map_smul, LinearMap.smul_apply, h]
        exact (smul_assoc r _ _).symm) fun w ↦ ?_
    rcases w with ⟨u', v', ⟨b⟩ | ⟨b, i, hb, rest⟩⟩
    · rw [indFreeAct_ofWord, indFreeActWord]
      change indFreeLiftLin BS F_S g ((op (BS.basis b) • x, 0) : (indFreeMod BS F_S X).M) = _
      rw [indFreeLiftLin_zero, hg_smul]
      exact congrArg (fun a ↦ op a • g x) (freeExtOfS_basis (F := F_S) b)
    · rw [indFreeAct_ofWord, indFreeActWord]
      let θ : ι → X.M →ₗ[R] N.M := fun j ↦
        { toFun := fun y ↦ op (freeExtGen BS F_S j) • g y
          map_add' := fun _ _ ↦ by rw [map_add, smul_add]
          map_smul' := fun r _ ↦ by change op _ • g (r • _) = r • _; rw [map_smul, smul_comm] }
      change g 0 + teEval BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X θ
        (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i _ _) = _
      rw [map_zero, zero_add, teEval_single]
      change op _ • op (freeExtGen BS F_S i) • g (op (BS.basis b) • x) = _
      rw [hg_smul, ← mul_smul, ← mul_smul, ← op_mul, ← op_mul, ← mul_assoc]
      refine congrArg (fun a ↦ op a • g x) ?_
      haveI := freeExtRing BS F_S
      exact (freeExtConsS_eq_mul BS F_S i (BS.basis b) _).symm.trans (freeExtOfWord_cons_eq b i hb rest).symm
  rcases z with ⟨x, t⟩
  let KT := twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X
  let θ : ι → X.M →ₗ[R] N.M := fun i ↦
    { toFun := fun x ↦ op (freeExtGen BS F_S i) • g x
      map_add' := fun _ _ ↦ by rw [map_add, smul_add]
      map_smul' := fun r _ ↦ by change op _ • g (r • _) = r • _; rw [map_smul, smul_comm] }
  change indFreeLiftLin BS F_S g
      ((indFreeAct BS F_S X u x + ((0, op u • t) : X.M × KT.M)) : (indFreeMod BS F_S X).M) =
    op u • (g x + teEval BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X θ t)
  rw [map_add, hact, smul_add]
  congr 1
  change g 0 + teEval BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X θ (op u • t) =
    op u • teEval BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X θ t
  rw [map_zero, zero_add, teEval_smul]

lemma indFreeLiftLin_mem {X : DifferentialGradedModule.{0, 0, 0} S}
    {N : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)} (g : X.M →ₗ[R] N.M) (k : ℤ)
    (hg_m : ∀ p x, x ∈ X.grading p → g x ∈ N.grading (p + k))
    {p : ℤ} {z : (indFreeMod BS F_S X).M} (hz : z ∈ (indFreeMod BS F_S X).grading p) :
    indFreeLiftLin BS F_S g z ∈ N.grading (p + k) := by
  refine add_mem (hg_m p z.1 hz.1) (Submodule.sum_mem _ fun i _ ↦ ?_)
  refine Submodule.span_induction (p := fun w _ ↦ teEvalCell BS.idem_mem BS.idem_d F_S (freeExtIncl BS F_S) X _ i w ∈
      N.grading (p + k))
    ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
    (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
    (show z.2 i ∈ dgExtGrading _ _ p from hz.2 i)
  rintro _ ⟨a, b, mv, yv, hm, hy, hab, rfl⟩
  exact N.mem_grading_congr (by omega)
    (N.smul_mem _ _ _ yv.1 (N.smul_mem _ _ _ _ (hg_m a mv.1 hm) (freeExtGen_mem BS F_S i)) hy)

/-- Universal strict `T`-module lift of `g : X ⟶ restrictScalars (freeExtIncl BS F_S) N`. -/
def indFreeLift {X : DifferentialGradedModule.{0, 0, 0} S}
    {N : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)}
    (g : X ⟶ restrictScalars (freeExtIncl BS F_S) N) : indFreeMod BS F_S X ⟶ N :=
  let IX := indFreeMod BS F_S X
  let F := indFreeLiftLin BS F_S g.toFun
  have hFsm := indFreeLiftLin_smul BS F_S g.toFun g.map_smul
  have hF0 := indFreeLiftLin_zero BS F_S g.toFun
  have hgd : ∀ x, g.toFun (X.d x) = N.d (g.toFun x) := fun x ↦ LinearMap.congr_fun g.map_d x
  { toFun := F
    map_smul := hFsm
    map_grading := fun p z hz ↦ N.mem_grading_congr (by omega)
      (indFreeLiftLin_mem BS F_S g.toFun 0 (fun q x hx ↦ N.mem_grading_congr (by omega) (g.map_grading q x hx)) hz)
    map_d := LinearMap.ext fun ⟨x, t⟩ ↦ by
      have hm_eq : ∀ xv : X.M, F (IX.d ((xv, 0) : IX.M)) = N.d (F ((xv, 0) : IX.M)) := fun xv ↦ by
        have hd0 : IX.d ((xv, 0) : IX.M) = ((X.d xv, 0) : IX.M) := by
          change (X.d xv, (twistExtMod _ _ _ _ _ X).d 0) + indFreeOmega BS F_S X 0 = _
          rw [map_zero, map_zero, add_zero]
        rw [hd0]
        change indFreeLiftLin BS F_S g.toFun ((X.d xv, 0) : (indFreeMod BS F_S X).M) =
          N.d (indFreeLiftLin BS F_S g.toFun ((xv, 0) : (indFreeMod BS F_S X).M))
        rw [hF0, hF0]; exact hgd xv
      change F (IX.d ((x, t) : IX.M)) = N.d (F ((x, t) : IX.M))
      rw [show ((x, t) : IX.M) = ((x, 0) : IX.M) + ((0, t) : IX.M) from
        Prod.ext (add_zero _).symm (zero_add _).symm, map_add, map_add, map_add, map_add, hm_eq]
      congr 1
      induction t using te_induction BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X with
      | h0 => rw [show ((0, 0) : IX.M) = 0 from rfl, map_zero, map_zero, map_zero]
      | hadd s₁ s₂ h1 h2 =>
        rw [show ((0, s₁ + s₂) : IX.M) = ((0, s₁) : IX.M) + ((0, s₂) : IX.M) from
          Prod.ext (add_zero _).symm rfl, map_add, map_add, map_add, map_add, h1, h2]
      | hsingle i mv yv =>
      induction mv using DirectSum.Decomposition.inductionOn (idemCorner X _ _ _).grading with
      | zero => rw [show teSingle _ _ _ _ _ _ i 0 yv = 0 by simp [teSingle],
          show ((0, 0) : IX.M) = 0 from rfl, map_zero, map_zero, map_zero]
      | add m₁ m₂ h1 h2 =>
        let s₁ := teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i m₁ yv
        let s₂ := teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i m₂ yv
        have hs : teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i (m₁ + m₂) yv = s₁ + s₂ := by
          dsimp only [teSingle, s₁, s₂]; rw [TensorProduct.add_tmul, Pi.single_add]
        rw [hs, show ((0, s₁ + s₂) : IX.M) = ((0, s₁) : IX.M) + ((0, s₂) : IX.M) from
          Prod.ext (add_zero _).symm rfl, map_add, map_add, map_add, map_add, h1, h2]
      | @homogeneous p mv =>
      induction yv using DirectSum.Decomposition.inductionOn
          ((idemRightProj (freeExtDGA BS F_S) _ _ _).shift (-F_S.K.deg i)).grading with
      | zero => rw [show teSingle _ _ _ _ _ _ i mv.1 0 = 0 by simp [teSingle],
          show ((0, 0) : IX.M) = 0 from rfl, map_zero, map_zero, map_zero]
      | add y₁ y₂ h1 h2 =>
        let s₁ := teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i mv.1 y₁
        let s₂ := teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i mv.1 y₂
        have hs : teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i mv.1 (y₁ + y₂) = s₁ + s₂ := by
          dsimp only [teSingle, s₁, s₂]; rw [TensorProduct.tmul_add, Pi.single_add]
        rw [hs, show ((0, s₁ + s₂) : IX.M) = ((0, s₁) : IX.M) + ((0, s₂) : IX.M) from
          Prod.ext (add_zero _).symm rfl, map_add, map_add, map_add, map_add, h1, h2]
      | @homogeneous q yv =>
        have hgm : freeExtGen BS F_S i * yv.1.1 ∈ (freeExtDGA BS F_S).grading (F_S.K.deg i + (q + -F_S.K.deg i)) :=
          SetLike.mul_mem_graded (freeExtGen_mem BS F_S i) yv.2
        have hmm : ((mv.1.1, 0) : IX.M) ∈ IX.grading p := ⟨mv.2, Submodule.zero_mem _⟩
        have hzs : ((0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i mv.1 yv.1) : IX.M) =
            IX.rmodule.toSMul.smul (op (freeExtGen BS F_S i * yv.1.1)) ((mv.1.1, 0) : IX.M) :=
          indFreeMod_zero_single BS F_S X i mv.1 yv.1
        change F (IX.d _) = N.d (F _)
        rw [hzs]
        have hFsm' : ∀ (z : IX.M) (u : (freeExtDGA BS F_S).A),
            F (IX.rmodule.toSMul.smul (op u) z) = op u • F z := hFsm
        have hleib : IX.d (IX.rmodule.toSMul.smul (op (freeExtGen BS F_S i * yv.1.1)) ((mv.1.1, 0) : IX.M)) =
            IX.rmodule.toSMul.smul (op (freeExtGen BS F_S i * yv.1.1)) (IX.d ((mv.1.1, 0) : IX.M)) +
            (p.negOnePow : ℤ) • IX.rmodule.toSMul.smul (op ((freeExtDGA BS F_S).d (freeExtGen BS F_S i * yv.1.1)))
              ((mv.1.1, 0) : IX.M) := IX.leibniz p _ _ _ hmm hgm
        rw [hleib, map_add, map_zsmul, hFsm', hFsm', hFsm',
          N.leibniz p _ _ _ (show F ((mv.1.1, 0) : IX.M) ∈ N.grading p from
            hF0 mv.1.1 ▸ g.map_grading p mv.1.1 mv.2) hgm, hm_eq mv.1.1] }

lemma indFreeLift_comp_unit {X : DifferentialGradedModule.{0, 0, 0} S}
    {N : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)}
    (g : X ⟶ restrictScalars (freeExtIncl BS F_S) N) :
    indFreeUnit BS F_S X ≫ (restrictScalarsFunctor (freeExtIncl BS F_S)).map (indFreeLift BS F_S g) = g :=
  DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ indFreeLiftLin_zero BS F_S g.toFun x)

lemma indFreeLift_unique {X : DifferentialGradedModule.{0, 0, 0} S}
    {N : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)}
    (f : indFreeMod BS F_S X ⟶ N) :
    indFreeLift BS F_S (indFreeUnit BS F_S X ≫ (restrictScalarsFunctor (freeExtIncl BS F_S)).map f) = f := by
  let IX := indFreeMod BS F_S X
  let F := indFreeLift BS F_S (indFreeUnit BS F_S X ≫ (restrictScalarsFunctor (freeExtIncl BS F_S)).map f)
  have h0 : ∀ x : X.M, F.toFun ((x, 0) : IX.M) = f.toFun ((x, 0) : IX.M) := fun x ↦
    indFreeLiftLin_zero BS F_S (DifferentialGradedModule.Hom.toFun
      (indFreeUnit BS F_S X ≫ (restrictScalarsFunctor (freeExtIncl BS F_S)).map f)) x
  apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; rintro ⟨x, t⟩
  rw [show ((x, t) : IX.M) = ((x, 0) : IX.M) + ((0, t) : IX.M) from
    Prod.ext (add_zero _).symm (zero_add _).symm, map_add, map_add, h0]
  congr 1
  induction t using te_induction BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X with
  | h0 => rw [show ((0, 0) : IX.M) = 0 from rfl, map_zero, map_zero]
  | hadd t₁ t₂ h1 h2 =>
    rw [show ((0, t₁ + t₂) : IX.M) = ((0, t₁) : IX.M) + ((0, t₂) : IX.M) from
      Prod.ext (add_zero _).symm rfl, map_add, map_add, h1, h2]
  | hsingle i mv yv =>
    rw [indFreeMod_zero_single]
    change F.toFun (op ((show (freeExtDGA BS F_S).A from freeExtGen BS F_S i) * yv.1) • (show IX.M from (mv.1, 0))) =
      f.toFun (op ((show (freeExtDGA BS F_S).A from freeExtGen BS F_S i) * yv.1) • (show IX.M from (mv.1, 0)))
    rw [F.map_smul, f.map_smul, h0]

/-- Lift an `S`-linear homotopy to a `T`-linear homotopy out of `indFreeMod`. -/
def indFreeLiftHomotopy {X : DifferentialGradedModule.{0, 0, 0} S}
    {N : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)}
    {f₁ f₂ : indFreeMod BS F_S X ⟶ N}
    (H : Homotopy
      (indFreeUnit BS F_S X ≫ (restrictScalarsFunctor (freeExtIncl BS F_S)).map f₁)
      (indFreeUnit BS F_S X ≫ (restrictScalarsFunctor (freeExtIncl BS F_S)).map f₂)) :
    Homotopy f₁ f₂ := by
  let IX := indFreeMod BS F_S X
  let HR : X.M →ₗ[R] N.M :=
    { toFun := fun x ↦ H.toLinearMap x
      map_add' := H.toLinearMap.map_add
      map_smul' := fun r x ↦ by
        have h1 := H.toLinearMap.map_smul (op (algebraMap R S.A r)) x
        rw [op_algebraMap_smul X r x] at h1
        exact h1.trans (op_algebraMap_smul (restrictScalars (freeExtIncl BS F_S) N) r (H.toLinearMap x)) }
  let L := indFreeLiftLin BS F_S HR
  have hLsm := indFreeLiftLin_smul BS F_S HR (fun x a ↦ H.toLinearMap.map_smul (op a) x)
  have hL0 := indFreeLiftLin_zero BS F_S HR
  have hLm : ∀ p (z : IX.M), z ∈ IX.grading p → L z ∈ N.grading (p - 1) := fun p z hz ↦
    N.mem_grading_congr (by omega)
      (indFreeLiftLin_mem BS F_S HR (-1) (fun q x hx ↦ N.mem_grading_congr (by omega) (H.map_grading q x hx)) hz)
  exact
    { toLinearMap := { toFun := L, map_add' := L.map_add, map_smul' := fun u z ↦ hLsm z u.unop }
      map_grading := hLm
      homotopy_eq := fun ⟨x, t⟩ ↦ by
        have hm_eq : ∀ xv : X.M, f₁.toFun ((xv, 0) : IX.M) - f₂.toFun ((xv, 0) : IX.M) =
            N.d (L ((xv, 0) : IX.M)) + L (IX.d ((xv, 0) : IX.M)) := fun xv ↦ by
          have hd0 : IX.d ((xv, 0) : IX.M) = ((X.d xv, 0) : IX.M) := by
            change (X.d xv, (twistExtMod _ _ _ _ _ X).d 0) + indFreeOmega BS F_S X 0 = _
            rw [map_zero, map_zero, add_zero]
          rw [hd0, hL0, hL0]; exact H.homotopy_eq xv
        have ht_eq : ∀ s, f₁.toFun ((0, s) : IX.M) - f₂.toFun ((0, s) : IX.M) =
            N.d (L ((0, s) : IX.M)) + L (IX.d ((0, s) : IX.M)) := fun s ↦ by
          induction s using te_induction BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X with
          | h0 => rw [show ((0, 0) : IX.M) = 0 from rfl]; simp
          | hadd s₁ s₂ h1 h2 =>
            rw [show ((0, s₁ + s₂) : IX.M) = ((0, s₁) : IX.M) + ((0, s₂) : IX.M) from
              Prod.ext (add_zero _).symm rfl]
            simp only [map_add]
            calc _ = (f₁.toFun ((0, s₁) : IX.M) - f₂.toFun ((0, s₁) : IX.M)) +
                  (f₁.toFun ((0, s₂) : IX.M) - f₂.toFun ((0, s₂) : IX.M)) := by abel
              _ = _ := by rw [h1, h2]; abel
          | hsingle i mv yv =>
          induction mv using DirectSum.Decomposition.inductionOn (idemCorner X _ _ _).grading with
          | zero => rw [show teSingle _ _ _ _ _ _ i 0 yv = 0 by simp [teSingle],
              show ((0, 0) : IX.M) = 0 from rfl]; simp
          | add m₁ m₂ h1 h2 =>
            let s₁ := teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i m₁ yv
            let s₂ := teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i m₂ yv
            have hs : teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i (m₁ + m₂) yv = s₁ + s₂ := by
              dsimp only [teSingle, s₁, s₂]; rw [TensorProduct.add_tmul, Pi.single_add]
            rw [hs, show ((0, s₁ + s₂) : IX.M) = ((0, s₁) : IX.M) + ((0, s₂) : IX.M) from
              Prod.ext (add_zero _).symm rfl]
            simp only [map_add]
            calc _ = (f₁.toFun ((0, s₁) : IX.M) - f₂.toFun ((0, s₁) : IX.M)) +
                  (f₁.toFun ((0, s₂) : IX.M) - f₂.toFun ((0, s₂) : IX.M)) := by abel
              _ = _ := by rw [h1, h2]; abel
          | @homogeneous p mv =>
          induction yv using DirectSum.Decomposition.inductionOn
              ((idemRightProj (freeExtDGA BS F_S) _ _ _).shift (-F_S.K.deg i)).grading with
          | zero => rw [show teSingle _ _ _ _ _ _ i mv.1 0 = 0 by simp [teSingle],
              show ((0, 0) : IX.M) = 0 from rfl]; simp
          | add y₁ y₂ h1 h2 =>
            let s₁ := teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i mv.1 y₁
            let s₂ := teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i mv.1 y₂
            have hs : teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i mv.1 (y₁ + y₂) = s₁ + s₂ := by
              dsimp only [teSingle, s₁, s₂]; rw [TensorProduct.tmul_add, Pi.single_add]
            rw [hs, show ((0, s₁ + s₂) : IX.M) = ((0, s₁) : IX.M) + ((0, s₂) : IX.M) from
              Prod.ext (add_zero _).symm rfl]
            simp only [map_add]
            calc _ = (f₁.toFun ((0, s₁) : IX.M) - f₂.toFun ((0, s₁) : IX.M)) +
                  (f₁.toFun ((0, s₂) : IX.M) - f₂.toFun ((0, s₂) : IX.M)) := by abel
              _ = _ := by rw [h1, h2]; abel
          | @homogeneous q yv =>
            have hgm : freeExtGen BS F_S i * yv.1.1 ∈ (freeExtDGA BS F_S).grading (F_S.K.deg i + (q + -F_S.K.deg i)) :=
              SetLike.mul_mem_graded (freeExtGen_mem BS F_S i) yv.2
            have hmm : ((mv.1.1, 0) : IX.M) ∈ IX.grading p := ⟨mv.2, Submodule.zero_mem _⟩
            have hzs : ((0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S) X i mv.1 yv.1) : IX.M) =
                IX.rmodule.toSMul.smul (op (freeExtGen BS F_S i * yv.1.1)) ((mv.1.1, 0) : IX.M) :=
              indFreeMod_zero_single BS F_S X i mv.1 yv.1
            have hleib : IX.d (IX.rmodule.toSMul.smul (op (freeExtGen BS F_S i * yv.1.1)) ((mv.1.1, 0) : IX.M)) =
                IX.rmodule.toSMul.smul (op (freeExtGen BS F_S i * yv.1.1)) (IX.d ((mv.1.1, 0) : IX.M)) +
                (p.negOnePow : ℤ) • IX.rmodule.toSMul.smul (op ((freeExtDGA BS F_S).d (freeExtGen BS F_S i * yv.1.1)))
                  ((mv.1.1, 0) : IX.M) := IX.leibniz p _ _ _ hmm hgm
            change f₁.toFun _ - f₂.toFun _ = N.d (L _) + L (IX.d _)
            rw [hzs, show f₁.toFun (IX.rmodule.toSMul.smul (op _) _) = op _ • f₁.toFun _ from f₁.map_smul _ _,
              show f₂.toFun (IX.rmodule.toSMul.smul (op _) _) = op _ • f₂.toFun _ from f₂.map_smul _ _,
              ← smul_sub, hm_eq mv.1.1, smul_add,
              show L (IX.rmodule.toSMul.smul (op _) _) = op _ • L _ from hLsm _ _,
              N.leibniz (p - 1) _ _ _ (hLm p _ hmm) hgm, hleib, map_add, map_zsmul,
              show L (IX.rmodule.toSMul.smul (op _) (IX.d _)) = op _ • L (IX.d _) from hLsm _ _,
              show L (IX.rmodule.toSMul.smul (op ((freeExtDGA BS F_S).d _)) _) = _ from hLsm _ _,
              fte_negOnePow_sub_one, neg_smul]; abel
        change f₁.toFun ((x, t) : IX.M) - f₂.toFun ((x, t) : IX.M) =
          N.d (L ((x, t) : IX.M)) + L (IX.d ((x, t) : IX.M))
        rw [show ((x, t) : IX.M) = ((x, 0) : IX.M) + ((0, t) : IX.M) from
          Prod.ext (add_zero _).symm (zero_add _).symm]; simp only [map_add]
        calc _ = (f₁.toFun ((x, 0) : IX.M) - f₂.toFun ((x, 0) : IX.M)) +
              (f₁.toFun ((0, t) : IX.M) - f₂.toFun ((0, t) : IX.M)) := by abel
          _ = _ := by rw [hm_eq x, ht_eq t]; abel }

lemma kProj_indFreeMod {X : DifferentialGradedModule.{0, 0, 0} S} (hX : kProj S X) :
    kProj (freeExtDGA BS F_S) (indFreeMod BS F_S X) := by
  refine (General.leftOrthogonal_acyclic_iff _).2 fun N hN f ↦ ?_
  obtain ⟨H⟩ := (General.leftOrthogonal_acyclic_iff _).1 hX (restrictScalars (freeExtIncl BS F_S) N) hN
    (indFreeUnit BS F_S X ≫ (restrictScalarsFunctor (freeExtIncl BS F_S)).map f)
  exact ⟨by simpa [CategoryTheory.Limits.comp_zero] using indFreeLiftHomotopy BS F_S (f₂ := 0) H⟩

/-- The variation map `indFreeAlpha M : M|_S ⊗_S K_S ⊗_S T ⟶ indFreeMod M|_S` for `M : DGMod T`. -/
def indFreeAlpha (M : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)) :
    twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S)
        (restrictScalars (freeExtIncl BS F_S) M) ⟶
      indFreeMod BS F_S (restrictScalars (freeExtIncl BS F_S) M) :=
  let ιS := freeExtIncl BS F_S
  let MS := restrictScalars ιS M
  have hα := teAlpha_dRight F_S ιS BS.idem_mem BS.idem_self
    (freeExtGen BS F_S) (freeExtGen_mem BS F_S) (freeExtGen_left BS F_S) (freeExtGen_right BS F_S)
    (fun i ↦ freeExtD_ofGen BS F_S i) (indFreeUnit BS F_S MS)
  teHomOfFamily BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS _ hα.1 hα.2.1 hα.2.2.1 hα.2.2.2

/-- The augmentation `indFreeAug M : indFreeMod M|_S ⟶ M`. -/
def indFreeAug (M : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)) :
    indFreeMod BS F_S (restrictScalars (freeExtIncl BS F_S) M) ⟶ M :=
  indFreeLift BS F_S (𝟙 _)

lemma indFreeAug_comp_alpha (M : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)) (k) :
    (indFreeAug BS F_S M).toFun ((indFreeAlpha BS F_S M).toFun k) = 0 := by
  let ιS := freeExtIncl BS F_S
  let MS := restrictScalars ιS M
  let aug := indFreeAug BS F_S M
  induction k using te_induction BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS with
  | h0 => simp
  | hadd _ _ h1 h2 => simp only [map_add] at *; rw [h1, h2, add_zero]
  | hsingle i mv yv =>
    change aug.toFun (teEval _ _ _ _ _ _ _ (teSingle _ _ _ _ _ _ i mv yv)) = 0
    rw [teEval_single, aug.map_smul]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [map_sub, aug.map_smul]
    have h0 := indFreeLiftLin_zero BS F_S (DifferentialGradedModule.Hom.toFun (𝟙 MS))
    let m1 : M.M := mv.1
    change op yv.1 • (aug.toFun (((op (freeExtGen BS F_S i) • m1 : M.M), 0) : (indFreeMod BS F_S MS).M) -
      op (freeExtGen BS F_S i) • aug.toFun ((m1, 0) : (indFreeMod BS F_S MS).M)) = 0
    rw [show aug.toFun (((op (freeExtGen BS F_S i) • m1 : M.M), 0) : (indFreeMod BS F_S MS).M) =
        op (freeExtGen BS F_S i) • m1 from h0 (op (freeExtGen BS F_S i) • m1),
      show aug.toFun ((m1, 0) : (indFreeMod BS F_S MS).M) = m1 from h0 m1, sub_self, smul_zero]

/-- Recursive splitting on alternating words for the variation resolution of `M : DGMod T`. -/
def indFreeSplitWord (M : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)) :
    ∀ {u v : Fin n} (_w : ExtWord BS F_S u v) (i : ι), u = F_S.vR i →
      M.M →ₗ[R] (twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S)
        (restrictScalars (freeExtIncl BS F_S) M)).M
  | _, _, .base b, i, hu =>
    let yw : ((idemRightProj (freeExtDGA BS F_S) ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vR i)))
        ((freeExtIncl BS F_S).map_grading 0 _ (BS.idem_mem _))
        (((freeExtIncl BS F_S).map_d _).symm.trans (by rw [BS.idem_d, map_zero]))).shift (-F_S.K.deg i)).M :=
      ⟨freeExtOfWord BS F_S ⟨BS.bLeft b, BS.bRight b, .base b⟩,
        freeExtOfWord_idem_left BS F_S _ hu⟩
    { toFun := fun m ↦ -teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S)
        (restrictScalars (freeExtIncl BS F_S) M) i
        ⟨op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m, by
          change op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) •
            op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m = _
          rw [← mul_smul, ← op_mul, ← map_mul, BS.idem_self]⟩ yw
      map_add' := fun m₁ m₂ ↦ by
        rw [← neg_add]; congr 1
        dsimp only [teSingle]; rw [← Pi.single_add, ← TensorProduct.add_tmul]
        exact congrArg (Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S (freeExtIncl BS F_S)
          (restrictScalars (freeExtIncl BS F_S) M) k).M) i)
          (congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
            change op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • (m₁ + m₂) =
              op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m₁ +
              op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m₂
            exact smul_add _ m₁ m₂)))
      map_smul' := fun r m ↦ by
        rw [RingHom.id_apply, smul_neg]; congr 1
        dsimp only [teSingle]; rw [← Pi.single_smul, TensorProduct.smul_tmul']
        exact congrArg (Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S (freeExtIncl BS F_S)
          (restrictScalars (freeExtIncl BS F_S) M) k).M) i)
          (congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
            change op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • (r • m) =
              r • (op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m)
            exact smul_comm _ r m))) }
  | _, v, .cons b j hb rest, i, hu =>
    let yw : ((idemRightProj (freeExtDGA BS F_S) ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vR i)))
        ((freeExtIncl BS F_S).map_grading 0 _ (BS.idem_mem _))
        (((freeExtIncl BS F_S).map_d _).symm.trans (by rw [BS.idem_d, map_zero]))).shift (-F_S.K.deg i)).M :=
      ⟨freeExtOfWord BS F_S ⟨BS.bLeft b, v, .cons b j hb rest⟩,
        freeExtOfWord_idem_left BS F_S _ hu⟩
    let step : M.M →ₗ[R] M.M :=
      { toFun := fun m ↦ op (freeExtGen BS F_S i * (freeExtIncl BS F_S).toAlgebraHom (BS.basis b)) • m
        map_add' := smul_add _
        map_smul' := fun r _ ↦ smul_comm _ r _ }
    (indFreeSplitWord M rest j rfl).comp step -
      { toFun := fun m ↦ teSingle BS.idem_mem BS.idem_d BS.idem_self F_S (freeExtIncl BS F_S)
          (restrictScalars (freeExtIncl BS F_S) M) i
          ⟨op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m, by
            change op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) •
              op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m = _
            rw [← mul_smul, ← op_mul, ← map_mul, BS.idem_self]⟩ yw
        map_add' := fun m₁ m₂ ↦ by
          dsimp only [teSingle]; rw [← Pi.single_add, ← TensorProduct.add_tmul]
          exact congrArg (Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S (freeExtIncl BS F_S)
            (restrictScalars (freeExtIncl BS F_S) M) k).M) i)
            (congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
              change op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • (m₁ + m₂) =
                op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m₁ +
                op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m₂
              exact smul_add _ m₁ m₂)))
        map_smul' := fun r m ↦ by
          rw [RingHom.id_apply]
          dsimp only [teSingle]; rw [← Pi.single_smul, TensorProduct.smul_tmul']
          exact congrArg (Pi.single (M := fun k ↦ (teCell BS.idem_mem BS.idem_d F_S (freeExtIncl BS F_S)
            (restrictScalars (freeExtIncl BS F_S) M) k).M) i)
            (congrArg (· ⊗ₜ[R] _) (Subtype.ext (by
              change op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • (r • m) =
                r • (op ((freeExtIncl BS F_S).toAlgebraHom (BS.idem (F_S.vL i))) • m)
              exact smul_comm _ r m))) }

lemma indFree_coneToQuot_isIso (M : DifferentialGradedModule.{0, 0, 0} (freeExtDGA BS F_S)) :
    IsIso ((quasiIsomorphisms' (freeExtDGA BS F_S)).Q.map
      ((toHomotopyCategory _).map (coneToQuotHom
        (indFreeAlpha BS F_S M) (indFreeAug BS F_S M) (indFreeAug_comp_alpha BS F_S M)))) := by
  let T := freeExtDGA BS F_S
  let ιS := freeExtIncl BS F_S
  let MS := restrictScalars ιS M
  let KT := twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS
  let α := indFreeAlpha BS F_S M
  let aug := indFreeAug BS F_S M
  let IM := indFreeMod BS F_S MS
  have hα_single : ∀ i mv yv,
      α.toFun (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yv) =
        ((indFreeAct BS F_S MS yv.1 (op (freeExtGen BS F_S i) • (show M.M from mv.1)) -
          ((0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yv) : MS.M × KT.M)) : IM.M) := fun i mv yv ↦ by
    change teEval _ _ _ _ _ _ _ (teSingle _ _ _ _ _ _ i mv yv) = _
    rw [teEval_single]; dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_sub, ← mul_smul, ← op_mul]
    have hzs := (indFreeMod_zero_single BS F_S MS i mv yv).symm
    refine congrArg₂ (· - ·) ?_ hzs
    change ((indFreeAct BS F_S MS yv.1 (op (freeExtGen BS F_S i) • (show M.M from mv.1)) +
      ((0, op yv.1 • (0 : KT.M)) : MS.M × KT.M)) : MS.M × KT.M) = _
    rw [smul_zero]; exact Prod.ext (add_zero _) (add_zero _)
  let hCell (i : ι) : (teCell BS.idem_mem BS.idem_d F_S ιS MS i).M →ₗ[R] KT.M :=
    TensorProduct.lift (freeExtLiftWord BS F_S (fun w ↦
      if h : w.1 = F_S.vR i then indFreeSplitWord BS F_S M w.2.2 i h else 0) |>.flip |>.compl₁₂
      (idemCornerSub MS (BS.idem (F_S.vL i))).subtype
      { toFun := fun y ↦ y.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl })
  let hKT : KT.M →ₗ[R] KT.M :=
    { toFun := fun t ↦ ∑ i, hCell i (t i)
      map_add' := fun _ _ ↦ by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ map_add _ _ _
      map_smul' := fun r t ↦ by
        simp only [RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ map_smul (hCell i) r (t i) }
  let h : (indFreeMod BS F_S MS).M →ₗ[R] KT.M := hKT.comp (LinearMap.snd R _ _)
  have hh_single : ∀ i mv (u v : Fin n) (w : ExtWord BS F_S u v) (hu : u = F_S.vR i),
      let yw : ((idemRightProj T _ _ _).shift (-F_S.K.deg i)).M :=
        ⟨freeExtOfWord BS F_S ⟨u, v, w⟩, freeExtOfWord_idem_left BS F_S _ hu⟩
      hKT (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yw) =
        indFreeSplitWord BS F_S M w i hu mv.1 := by
    intro i mv u v w hu yw
    change ∑ j, hCell j (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i (mv ⊗ₜ[R] yw) j) = _
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
      change freeExtLiftWord BS F_S (fun w' ↦ if h' : w'.1 = F_S.vR i then indFreeSplitWord BS F_S M w'.2.2 i h' else 0)
        (freeExtOfWord BS F_S ⟨u, v, w⟩) mv.1 = _
      rw [freeExtLiftWord_ofWord, dif_pos hu]
    · intro j _ hji; rw [Pi.single_eq_of_ne hji, map_zero]
    · simp
  have hword_props : ∀ {u v : Fin n} (w : ExtWord BS F_S u v) (i : ι) (hu : u = F_S.vR i),
      (∀ p (m : M.M), m ∈ M.grading p →
        indFreeSplitWord BS F_S M w i hu m ∈ KT.grading (p + F_S.K.deg i + w.deg)) ∧
      (∀ (mv : (idemCorner MS (BS.idem (F_S.vL i)) (BS.idem_mem _) (BS.idem_d _)).M),
        let yw : ((idemRightProj T _ _ _).shift (-F_S.K.deg i)).M :=
          ⟨freeExtOfWord BS F_S ⟨u, v, w⟩, freeExtOfWord_idem_left BS F_S _ hu⟩
        h (α.toFun (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yw)) =
          teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yw ∧
        α.toFun (indFreeSplitWord BS F_S M w i hu mv.1) +
          (show IM.M from (op ((freeExtGen BS F_S i : T.A) * (show T.A from freeExtOfWord BS F_S ⟨u, v, w⟩)) •
            (show M.M from mv.1), 0)) =
          (show IM.M from (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yw))) := by
    intro u v w
    induction w with
    | base b =>
      intro i hu
      refine ⟨fun p m hm ↦ ?_, fun mv ↦ ?_⟩
      · change -teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i _ _ ∈ KT.grading _
        refine neg_mem fun j ↦ ?_
        change Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i _ j ∈ _
        by_cases h : j = i
        · subst h; rw [Pi.single_eq_same]
          exact Submodule.subset_span ⟨p, BS.bDeg b + F_S.K.deg j, _, _,
            M.mem_grading_congr (by omega) (M.smul_mem p 0 m _ hm (ιS.map_grading 0 _ (BS.idem_mem _))),
            show freeExtOfWord BS F_S ⟨BS.bLeft b, BS.bRight b, .base b⟩ ∈ T.grading (BS.bDeg b + F_S.K.deg j + -F_S.K.deg j) from
              (regularModule T).mem_grading_congr (by simp [ExtWord.deg]) (freeExtOfWord_mem _),
            by simp [ExtWord.deg]; omega, rfl⟩
        · simp [Pi.single_eq_of_ne h]
      · intro yw
        have hmv_id : (⟨op (ιS.toAlgebraHom (BS.idem (F_S.vL i))) • (show M.M from mv.1), by
            change op (ιS.toAlgebraHom (BS.idem (F_S.vL i))) • op (ιS.toAlgebraHom (BS.idem (F_S.vL i))) • (show M.M from mv.1) = _
            rw [← mul_smul, ← op_mul, ← map_mul, BS.idem_self]⟩ :
            (idemCorner MS (BS.idem (F_S.vL i)) (BS.idem_mem _) (BS.idem_d _)).M) = mv :=
          Subtype.ext mv.2
        have ha : α.toFun (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yw) =
            (show IM.M from (op ((freeExtGen BS F_S i : T.A) *
                (show T.A from freeExtOfWord BS F_S ⟨BS.bLeft b, BS.bRight b, .base b⟩)) • (show M.M from mv.1),
              -teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yw)) := by
          rw [hα_single, show yw.1 = freeExtOfWord BS F_S _ from rfl, indFreeAct_ofWord, indFreeActWord]
          refine Prod.ext (by
            change op (BS.basis b) • (show MS.M from op (freeExtGen BS F_S i) • (show M.M from mv.1)) - 0 = _
            rw [sub_zero]; change op (ιS.toAlgebraHom (BS.basis b)) • op (freeExtGen BS F_S i) • (show M.M from mv.1) = _
            rw [← mul_smul, ← op_mul, show ιS.toAlgebraHom (BS.basis b) = freeExtOfWord BS F_S _ from
              freeExtOfS_basis (F := F_S) b]) (zero_sub _)
        refine ⟨?_, ?_⟩
        · change hKT (α.toFun _).2 = _
          rw [ha, map_neg, hh_single]
          · change -(-teSingle _ _ _ _ _ _ i _ yw) = _; rw [neg_neg, hmv_id]
          · exact hu
        · change α.toFun (-teSingle _ _ _ _ _ _ i _ yw) + _ = _
          rw [hmv_id, map_neg, ha]
          exact Prod.ext (by change -_ + _ = 0; exact neg_add_cancel _)
            (by change -(-_) + 0 = _; rw [neg_neg, add_zero])
    | cons b j hb rest ih =>
      intro i hu
      obtain ⟨ih_m, ih_eq⟩ := ih j rfl
      refine ⟨fun p m hm ↦ ?_, fun mv ↦ ?_⟩
      · change indFreeSplitWord BS F_S M rest j rfl _ -
          teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i _ _ ∈ KT.grading _
        refine sub_mem ?_ fun l ↦ ?_
        · have := ih_m (p + (F_S.K.deg i + BS.bDeg b)) _
            (M.smul_mem p _ m _ hm (SetLike.mul_mem_graded (freeExtGen_mem BS F_S i)
              (ιS.map_grading _ _ (BS.basis_mem b))))
          exact KT.mem_grading_congr (by simp [ExtWord.deg]; omega) this
        · change Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) i _ l ∈ _
          by_cases h : l = i
          · subst h; rw [Pi.single_eq_same]
            exact Submodule.subset_span ⟨p, (ExtWord.cons b j hb rest).deg + F_S.K.deg l, _, _,
              M.mem_grading_congr (by omega) (M.smul_mem p 0 m _ hm (ιS.map_grading 0 _ (BS.idem_mem _))),
              show freeExtOfWord BS F_S ⟨BS.bLeft b, _, .cons b j hb rest⟩ ∈
                T.grading ((ExtWord.cons b j hb rest).deg + F_S.K.deg l + -F_S.K.deg l) from
                (regularModule T).mem_grading_congr (by simp [ExtWord.deg]) (freeExtOfWord_mem _), by omega, rfl⟩
          · simp [Pi.single_eq_of_ne h]
      · intro yw
        let mv' : (idemCorner MS (BS.idem (F_S.vL j)) (BS.idem_mem _) (BS.idem_d _)).M :=
          ⟨op ((show T.A from freeExtGen BS F_S i) * ιS.toAlgebraHom (BS.basis b)) • (show M.M from mv.1), by
            change op (ιS.toAlgebraHom (BS.idem (F_S.vL j))) • op _ • (show M.M from mv.1) = _
            rw [← mul_smul, ← op_mul, mul_assoc, ← map_mul, BS.basis_mul_idem, if_pos hb]⟩
        let yr : ((idemRightProj T (ιS.toAlgebraHom (BS.idem (F_S.vR j)))
          (ιS.map_grading 0 _ (BS.idem_mem _))
          ((ιS.map_d _).symm.trans (by rw [BS.idem_d, map_zero]))).shift (-F_S.K.deg j)).M :=
          ⟨freeExtOfWord BS F_S ⟨F_S.vR j, _, rest⟩, freeExtOfWord_idem_left BS F_S _ rfl⟩
        have hmv_id : (⟨op (ιS.toAlgebraHom (BS.idem (F_S.vL i))) • (show M.M from mv.1), by
            change op (ιS.toAlgebraHom (BS.idem (F_S.vL i))) • op (ιS.toAlgebraHom (BS.idem (F_S.vL i))) • (show M.M from mv.1) = _
            rw [← mul_smul, ← op_mul, ← map_mul, BS.idem_self]⟩ :
            (idemCorner MS (BS.idem (F_S.vL i)) (BS.idem_mem _) (BS.idem_d _)).M) = mv :=
          Subtype.ext mv.2
        have ha : α.toFun (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yw) =
            ((0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS j mv' yr -
              teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yw) : IM.M) := by
          rw [hα_single, show yw.1 = freeExtOfWord BS F_S _ from rfl, indFreeAct_ofWord, indFreeActWord]
          refine Prod.ext (sub_self _) (congrArg (· - _) (congrArg
            (Pi.single (M := fun k ↦ (teCell _ _ _ _ _ k).M) j) (congrArg (· ⊗ₜ[R] yr)
              (Subtype.ext (by
                change op (ιS.toAlgebraHom (BS.basis b)) • op (show T.A from freeExtGen BS F_S i) • (show M.M from mv.1) = _
                rw [← mul_smul, ← op_mul])))))
        refine ⟨?_, ?_⟩
        · change hKT (α.toFun _).2 = _
          rw [ha, map_sub, hh_single, hh_single]
          · change indFreeSplitWord BS F_S M rest j rfl mv'.1 -
              (indFreeSplitWord BS F_S M rest j rfl mv'.1 - teSingle _ _ _ _ _ _ i _ yw) = _
            rw [hmv_id]; abel
          · exact hu
        · let gi : T.A := freeExtGen BS F_S i
          let gj : T.A := freeExtGen BS F_S j
          let wb : T.A := freeExtOfWord BS F_S ⟨BS.bLeft b, _, .cons b j hb rest⟩
          let wr : T.A := freeExtOfWord BS F_S ⟨F_S.vR j, _, rest⟩
          have hwmul : gi * wb = gi * ιS.toAlgebraHom (BS.basis b) * (gj * wr) := by
            have hwb : wb = ιS.toAlgebraHom (BS.basis b) * gj * wr := by
              haveI := freeExtRing BS F_S
              exact (freeExtOfWord_cons_eq b j hb rest).trans (freeExtConsS_eq_mul BS F_S j _ _)
            rw [hwb]; simp only [mul_assoc]
          have hih := (ih_eq mv').2
          change α.toFun (indFreeSplitWord BS F_S M rest j rfl mv'.1 - teSingle _ _ _ _ _ _ i _ yw) +
            (show IM.M from (op (gi * wb) • (show M.M from mv.1), 0)) = _
          rw [hmv_id, map_sub, hwmul, op_mul, mul_smul]
          have hre : ∀ a b c : IM.M, (a - b) + c = (a + c) - b := fun _ _ _ ↦ by abel
          calc _ = (α.toFun (indFreeSplitWord BS F_S M rest j rfl mv'.1) +
                (show IM.M from (op (gj * wr) • (show M.M from mv'.1), 0))) -
                α.toFun (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yw) := hre _ _ _
            _ = _ := by
              rw [hih, ha]
              exact (show ∀ a b : KT.M, (show IM.M from (0, a)) - (show IM.M from (0, a - b)) = (show IM.M from (0, b)) from
                fun a b ↦ Prod.ext (sub_self _) (sub_sub_cancel a b)) _ _
  have hsingle_gen : ∀ i mv yv (P : KT.M → Prop) (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
      (hsmul : ∀ (r : R) a, P a → P (r • a))
      (hw : ∀ {u v : Fin n} (w : ExtWord BS F_S u v) (hu : u = F_S.vR i),
        P (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv
          ⟨freeExtOfWord BS F_S ⟨u, v, w⟩, freeExtOfWord_idem_left BS F_S _ hu⟩)),
      P (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv yv) := by
    intro i mv yv P h0 hadd hsmul hw
    let y_sub : T.A → ((idemRightProj T (ιS.toAlgebraHom (BS.idem (F_S.vR i)))
        (ιS.map_grading 0 _ (BS.idem_mem _))
        ((ιS.map_d _).symm.trans (by rw [BS.idem_d, map_zero]))).shift (-F_S.K.deg i)).M :=
      fun z ↦ ⟨ιS.toAlgebraHom (BS.idem (F_S.vR i)) * z, by
        change _ * (_ * _) = _; rw [← mul_assoc, ← map_mul, BS.idem_self]⟩
    have hy : yv = y_sub yv.1 := Subtype.ext yv.2.symm
    rw [hy]
    refine freeExtCarrier_induction (B := BS) (F := F_S) yv.1
      (by have : y_sub 0 = 0 := Subtype.ext (mul_zero _)
          rw [show y_sub (0 : ExtCarrier BS F_S) = 0 from this]
          simpa [teSingle] using h0)
      (fun y₁ y₂ h1 h2 ↦ by
        have : y_sub (y₁ + y₂) = y_sub y₁ + y_sub y₂ := Subtype.ext (mul_add _ _ _)
        dsimp only [teSingle] at *; rw [this, TensorProduct.tmul_add, Pi.single_add]; exact hadd _ _ h1 h2)
      (fun r y₁ h ↦ by
        have : y_sub (r • y₁) = r • y_sub y₁ := Subtype.ext (mul_smul_comm _ _ _)
        dsimp only [teSingle] at *; rw [this, TensorProduct.tmul_smul, Pi.single_smul]; exact hsmul r _ h)
      fun ⟨u, v, w⟩ ↦ by
        by_cases hu : u = F_S.vR i
        · have : y_sub (freeExtOfWord BS F_S ⟨u, v, w⟩) =
              ⟨freeExtOfWord BS F_S ⟨u, v, w⟩, freeExtOfWord_idem_left BS F_S _ hu⟩ :=
            Subtype.ext (freeExtOfWord_idem_left BS F_S _ hu)
          rw [this]; exact hw w hu
        · have : y_sub (freeExtOfWord BS F_S ⟨u, v, w⟩) = 0 := Subtype.ext (by
            letI := freeExtRing BS F_S
            change freeExtOfS BS F_S (BS.idem (F_S.vR i)) * freeExtOfWord BS F_S ⟨u, v, w⟩ = 0
            rw [freeExtOfS_mul_eq, freeExtMulLeftS_idem_ofWord, if_neg (Ne.symm hu)])
          rw [this]; simpa [teSingle] using h0
  refine isIso_Q_coneToQuotHom α aug (indFreeAug_comp_alpha BS F_S M)
    (LinearMap.inl R M.M _) h
    (fun _ _ hm ↦ ⟨hm, Submodule.zero_mem _⟩)
    (fun k ⟨_, t⟩ ⟨_, ht⟩ ↦ Submodule.sum_mem _ fun i _ ↦ by
      refine Submodule.span_induction (p := fun z _ ↦ hCell i z ∈ KT.grading k)
        ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
        (fun r _ _ h ↦ by rw [map_smul]; exact Submodule.smul_mem _ r h)
        (show t i ∈ dgExtGrading _ _ k from ht i)
      rintro _ ⟨a, b, mv, yv, hm, hy, hab, rfl⟩
      let fw : ExtIdx BS F_S → M.M →ₗ[R] KT.M := fun w ↦
        if h : w.1 = F_S.vR i then indFreeSplitWord BS F_S M w.2.2 i h else 0
      let y0 : ExtCarrier BS F_S := yv.1
      change freeExtLiftWord BS F_S fw y0 mv.1 ∈ KT.grading k
      rw [← Finsupp.sum_single y0, Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Submodule.sum_mem _ fun w hws ↦ ?_
      rw [show Finsupp.single w (y0 w) = y0 w • freeExtOfWord BS F_S w by simp [freeExtOfWord],
        map_smul, LinearMap.smul_apply, freeExtLiftWord_ofWord]
      refine Submodule.smul_mem _ _ ?_
      dsimp only [fw]
      split_ifs with hu
      · exact KT.mem_grading_congr (by have := hy w hws; omega) ((hword_props w.2.2 i hu).1 a mv.1 hm)
      · exact Submodule.zero_mem _)
    (fun m ↦ by
      change indFreeLiftLin BS F_S (DifferentialGradedModule.Hom.toFun (𝟙 MS)) ((m, 0) : IM.M) = m
      exact indFreeLiftLin_zero BS F_S (DifferentialGradedModule.Hom.toFun (𝟙 MS)) m)
    (fun k ↦ by
      induction k using te_induction BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS with
      | h0 => simp
      | hadd _ _ h1 h2 => simp only [map_add] at *; rw [h1, h2]
      | hsingle i mv yv =>
        exact hsingle_gen i mv yv (fun z ↦ h (α.toFun z) = z) (by simp)
          (fun _ _ h1 h2 ↦ by simp only [map_add, h1, h2])
          (fun r _ h ↦ by simp only [map_smul, h])
          (fun w hu ↦ ((hword_props w i hu).2 mv).1))
    (fun ⟨m, t⟩ ↦ by
      have hfa : ∀ (a b : IM.M), (a + b).1 = a.1 + b.1 := fun _ _ ↦ rfl
      have hsa : ∀ (a b : IM.M), (a + b).2 = a.2 + b.2 := fun _ _ ↦ rfl
      have hfs : ∀ (r : R) (a : IM.M), (r • a).1 = r • a.1 := fun _ _ ↦ rfl
      have hss : ∀ (r : R) (a : IM.M), (r • a).2 = r • a.2 := fun _ _ ↦ rfl
      have ht_eq : ∀ s : KT.M, α.toFun (hKT s) + (show IM.M from (aug.toFun (show IM.M from (0, s)), 0)) =
          (show IM.M from (0, s)) := fun s ↦ by
        induction s using te_induction BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS with
        | h0 =>
          have h00 : (show IM.M from (0, 0)) = 0 := rfl
          simp only [h00, map_zero, add_zero]
        | hadd s₁ s₂ h1 h2 =>
          rw [show (show IM.M from (0, s₁ + s₂)) = (show IM.M from (0, s₁)) + (show IM.M from (0, s₂)) from Prod.ext (add_zero _).symm rfl]
          simp only [map_add]
          exact Prod.ext (by
            have a1 := congrArg Prod.fst h1; have a2 := congrArg Prod.fst h2
            simp only [hfa, Prod.fst_add] at a1 a2 ⊢
            have ha : ∀ a b c d : M.M, (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ ↦ by abel
            rw [ha, a1, a2, add_zero])
            (by
            have b1 := congrArg Prod.snd h1; have b2 := congrArg Prod.snd h2
            simp only [hsa, Prod.snd_add, add_zero] at b1 b2 ⊢
            rw [b1, b2])
        | hsingle i mv yv =>
          refine hsingle_gen i mv yv
            (fun z ↦ α.toFun (hKT z) + (show IM.M from (aug.toFun (show IM.M from (0, z)), 0)) = (show IM.M from (0, z)))
            (by
              have h00 : (show IM.M from (0, 0)) = 0 := rfl
              simp only [h00, map_zero, add_zero])
            (fun z₁ z₂ h1 h2 ↦ by
              rw [show (show IM.M from (0, z₁ + z₂)) = (show IM.M from (0, z₁)) + (show IM.M from (0, z₂)) from Prod.ext (add_zero _).symm rfl]
              simp only [map_add]
              exact Prod.ext (by
                have a1 := congrArg Prod.fst h1; have a2 := congrArg Prod.fst h2
                simp only [hfa, Prod.fst_add] at a1 a2 ⊢
                have ha : ∀ a b c d : M.M, (a + b) + (c + d) = (a + c) + (b + d) := fun _ _ _ _ ↦ by abel
                rw [ha, a1, a2, add_zero])
                (by
                have b1 := congrArg Prod.snd h1; have b2 := congrArg Prod.snd h2
                simp only [hsa, Prod.snd_add, add_zero] at b1 b2 ⊢
                rw [b1, b2]))
            (fun r z₁ hz ↦ by
              rw [show (show IM.M from (0, r • z₁)) = r • (show IM.M from (0, z₁)) from Prod.ext (smul_zero _).symm rfl]
              simp only [map_smul]
              exact Prod.ext (by
                have a := congrArg Prod.fst hz; simp only [hfa, hfs, Prod.fst_add, Prod.fst_smul, smul_zero] at a ⊢
                rw [← smul_add, a, smul_zero])
                (by
                have b := congrArg Prod.snd hz; simp only [hsa, hss, Prod.snd_add, Prod.snd_smul, add_zero] at b ⊢
                rw [b]))
            fun w hu ↦ by
              rw [hh_single]
              have haug : aug.toFun (show IM.M from (0, teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i mv
                  ⟨freeExtOfWord BS F_S ⟨_, _, w⟩, freeExtOfWord_idem_left BS F_S _ hu⟩)) =
                  op ((freeExtGen BS F_S i : T.A) * (show T.A from freeExtOfWord BS F_S ⟨_, _, w⟩)) • (show M.M from mv.1) := by
                change (0 : M.M) + teEval BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS _
                  (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS MS i _ _) = _
                rw [zero_add, teEval_single]
                change op _ • op (freeExtGen BS F_S i) • (show M.M from mv.1) = _
                rw [← mul_smul, ← op_mul]
              rw [haug]; exact ((hword_props w i hu).2 mv).2
      change α.toFun (hKT t) + (show IM.M from (aug.toFun (show IM.M from (m, t)), 0)) = (show IM.M from (m, t))
      rw [show (show IM.M from (m, t)) = (show IM.M from (m, 0)) + (show IM.M from (0, t)) from
        Prod.ext (add_zero _).symm (zero_add _).symm, map_add,
        show aug.toFun (show IM.M from (m, 0)) = m from indFreeLiftLin_zero BS F_S (DifferentialGradedModule.Hom.toFun (𝟙 MS)) m]
      have h1 := ht_eq t
      exact Prod.ext (by
        have a := congrArg Prod.fst h1; simp only [hfa, Prod.fst_add] at a ⊢
        have ha : ∀ x y z : M.M, x + (y + z) = y + (x + z) := fun _ _ _ ↦ by abel
        rw [ha, a, add_zero])
        (by
        have b := congrArg Prod.snd h1; simp only [hsa, Prod.snd_add, add_zero, zero_add] at b ⊢
        exact b))

end IndFree

end TwistedResolutions

/-! ## Section 4: `sqzToFreeExt` is a homological epimorphism -/

section HomologicalEpi

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'

/-- Transport `sandMap` along `envMap φ` along a strict `C`-module isomorphism `e : MC ≅ M|_φ`. -/
private lemma sandMap_envMap {C S B T : DifferentialGradedAlgebra.{0, 0} R}
    (φ : C.Hom S) (ιS : S.Hom T) (incl : C.Hom B) (ψ : B.Hom T)
    (hcomm : ∀ c, ιS.toAlgebraHom (φ.toAlgebraHom c) = ψ.toAlgebraHom (incl.toAlgebraHom c))
    {M : DifferentialGradedModule.{0, 0, 0} S} {MC : DifferentialGradedModule.{0, 0, 0} C}
    (e : MC ≅ restrictScalars φ M)
    {N : DifferentialGradedModule.{0, 0, 0} T}
    (d : ℤ) (θ : M.M →ₗ[R] N.M) (u : (Env.E C).A) :
    (sandMap (M := M) (N := N) ιS d θ ((envMap φ).toAlgebraHom u)).comp e.hom.toFun =
      sandMap (M := MC) (N := restrictScalars ψ N) incl d (θ.comp e.hom.toFun) u := by
  ext m
  induction u using Env.induction_pt C generalizing m with
  | h0 => simp only [LinearMap.comp_apply, map_zero, LinearMap.zero_apply]; rfl
  | hadd u₁ u₂ h1 h2 =>
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1 m, h2 m]; rfl
  | hpt a _ r s hr _ =>
    rw [LinearMap.comp_apply, envMap_pt, sandMap_pt_of_mem ιS d θ (φ.map_grading a r hr)]
    refine Eq.trans ?_ (sandMap_pt_of_mem (M := MC) (N := restrictScalars ψ N) incl d (θ.comp e.hom.toFun) hr s m).symm
    change ((a * d).negOnePow : ℤ) • (op (ιS.toAlgebraHom (φ.toAlgebraHom s)) • θ (op (φ.toAlgebraHom r) • (show M.M from e.hom.toFun m))) =
      ((a * d).negOnePow : ℤ) • (op (ψ.toAlgebraHom (incl.toAlgebraHom s)) • θ (e.hom.toFun (op r • m)))
    rw [hcomm s]
    have he : e.hom.toFun (op r • m) = op (φ.toAlgebraHom r) • (show M.M from e.hom.toFun m) := e.hom.map_smul m r
    rw [he]

/-- Specialization of `sandMap_envMap` for `MC = restrictScalars φ M`. -/
lemma sandMap_envMap_restrict {C S B T : DifferentialGradedAlgebra.{0, 0} R}
    (φ : C.Hom S) (ιS : S.Hom T) (incl : C.Hom B) (ψ : B.Hom T)
    (hcomm : ∀ c, ιS.toAlgebraHom (φ.toAlgebraHom c) = ψ.toAlgebraHom (incl.toAlgebraHom c))
    {M : DifferentialGradedModule.{0, 0, 0} S} {N : DifferentialGradedModule.{0, 0, 0} T}
    (d : ℤ) (θ : M.M →ₗ[R] N.M) (u : (Env.E C).A) :
    sandMap (M := M) (N := N) ιS d θ ((envMap φ).toAlgebraHom u) =
      sandMap (M := restrictScalars φ M) (N := restrictScalars ψ N) incl d θ u :=
  sandMap_envMap φ ιS incl ψ hcomm (Iso.refl (restrictScalars φ M)) d θ u

/-- `sandMap` commutes with `f : S ⟶ T` via `envMap`. -/
lemma sandMap_comp_right {C S T : DifferentialGradedAlgebra.{0, 0} R}
    (φ : C.Hom S) (ιS : S.Hom T)
    {M : DifferentialGradedModule.{0, 0, 0} C} {N : DifferentialGradedModule.{0, 0, 0} S}
    {P : DifferentialGradedModule.{0, 0, 0} T}
    (u : M ⟶ restrictScalars φ N) (d : ℤ) (θ : N.M →ₗ[R] P.M) (z : (Env.E C).A) :
    (sandMap (M := N) (N := P) ιS d θ ((envMap φ).toAlgebraHom z)).comp u.toFun =
      sandMap (M := M) (N := P) (ιS.comp φ) d (θ.comp u.toFun) z := by
  ext m
  induction z using Env.induction_pt C generalizing m with
  | h0 => simp [map_zero]
  | hadd z₁ z₂ h1 h2 => simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply] at *; rw [h1, h2]
  | hpt a _ r s hr _ =>
    simp only [LinearMap.comp_apply, envMap_pt, sandMap_pt_of_mem ιS d θ (φ.map_grading a r hr),
      sandMap_pt_of_mem (ιS.comp φ) d _ hr]
    have hus : (show N.M from u.toFun (op r • m)) = op (φ.toAlgebraHom r) • (show N.M from u.toFun m) := u.map_smul m r
    exact congrArg (fun x ↦ ((a * d).negOnePow : ℤ) • op (ιS.toAlgebraHom (φ.toAlgebraHom s)) • θ x) hus.symm

/-- `sandMap` commutes with postcomposition by a chain-and-module map. -/
lemma sandMap_postcomp {C S : DifferentialGradedAlgebra.{0, 0} R} (φ : C.Hom S)
    {M N : DifferentialGradedModule.{0, 0, 0} C} {P : DifferentialGradedModule.{0, 0, 0} S}
    (u : N ⟶ restrictScalars φ P) (d : ℤ) (θ : M.M →ₗ[R] N.M) (z : (Env.E C).A) :
    u.toFun.comp (sandMap (M := M) (N := N) (DifferentialGradedAlgebra.idHom C) d θ z) =
      sandMap (M := M) (N := P) φ d (u.toFun.comp θ) z := by
  ext m
  induction z using Env.induction_pt C generalizing m with
  | h0 => simp only [LinearMap.comp_apply, map_zero, LinearMap.zero_apply]; rfl
  | hadd z₁ z₂ h1 h2 =>
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1 m, h2 m]; rfl
  | hpt a _ r s hr _ =>
    rw [LinearMap.comp_apply, sandMap_pt_of_mem (DifferentialGradedAlgebra.idHom C) d θ hr s m, map_zsmul]
    refine Eq.trans ?_ (sandMap_pt_of_mem (M := M) (N := P) φ d (u.toFun.comp θ) hr s m).symm
    change ((a * d).negOnePow : ℤ) • (show P.M from u.toFun (op s • θ (op r • m))) =
      ((a * d).negOnePow : ℤ) • op (φ.toAlgebraHom s) • (show P.M from u.toFun (θ (op r • m)))
    congr 1; exact u.map_smul (θ (op r • m)) s

/-- Right-multiplication map `y ↦ op a • y` as an `R`-linear endomorphism of `M`. -/
def fteRightMulLin {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) : M.M →ₗ[R] M.M where
  toFun m := op a • m
  map_add' := smul_add (op a)
  map_smul' r m := smul_comm (op a) r m

lemma dRight_fteRightMulLin {A : DifferentialGradedAlgebra.{0, 0} R}
    (M : DifferentialGradedModule.{0, 0, 0} A) (a : A.A) :
    dRight M M (fteRightMulLin M a) = fteRightMulLin M (A.d a) := by
  rw [dRight_eq_iff]; intro p m hm
  change M.d (op a • m) = op a • M.d m + (p.negOnePow : ℤ) • (op (A.d a) • m)
  induction a using DirectSum.Decomposition.inductionOn A.grading with
  | zero => simp [MulOpposite.op_zero]
  | add _ _ h1 h2 => simp only [MulOpposite.op_add, add_smul, map_add, smul_add, h1, h2]; abel
  | @homogeneous q a => exact M.leibniz p q m a.1 hm a.2

lemma sandMap_fteRightMulLin {C S : DifferentialGradedAlgebra.{0, 0} R} (φ : C.Hom S)
    (M : DifferentialGradedModule.{0, 0, 0} S) (d : ℤ) (w : S.A) (z : (Env.E C).A) :
    sandMap (M := restrictScalars φ M) (N := M) φ d (fteRightMulLin M w) z =
      fteRightMulLin M (envActAlong C φ.toAlgebraHom d w z) := by
  ext m
  induction z using Env.induction_pt C generalizing m with
  | h0 => simp [map_zero, fteRightMulLin, MulOpposite.op_zero]
  | hadd z₁ z₂ h1 h2 =>
    rw [map_add, LinearMap.add_apply, h1 m, h2 m, map_add]
    change op (envActAlong C φ.toAlgebraHom d w z₁) • (show M.M from m) +
        op (envActAlong C φ.toAlgebraHom d w z₂) • (show M.M from m) =
      op (envActAlong C φ.toAlgebraHom d w z₁ + envActAlong C φ.toAlgebraHom d w z₂) • (show M.M from m)
    rw [MulOpposite.op_add, add_smul]
  | hpt a _ r s hr _ =>
    rw [sandMap_pt_of_mem φ d _ hr, envActAlong_pt_of_mem C φ.toAlgebraHom d w hr s]
    change ((a * d).negOnePow : ℤ) • (op (φ.toAlgebraHom s) • op w • op (φ.toAlgebraHom r) • (show M.M from m)) =
      op (((a * d).negOnePow : ℤ) • (φ.toAlgebraHom r * w * φ.toAlgebraHom s)) • (show M.M from m)
    rw [← mul_smul, ← op_mul, ← mul_smul, ← op_mul, ← mul_assoc,
      show op (((a * d).negOnePow : ℤ) • (φ.toAlgebraHom r * w * φ.toAlgebraHom s)) =
        ((a * d).negOnePow : ℤ) • op (φ.toAlgebraHom r * w * φ.toAlgebraHom s) from rfl,
      smul_assoc]

lemma sandMap_idem_right {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    {eL eR : A.A} (heL_m : eL ∈ A.grading 0) (heL_i : eL * eL = eL) (heR_i : eR * eR = eR)
    {d m₀ : ℤ} (θ : M.M →ₗ[R] N.M) {u : (Env.E A).A} (hu : u ∈ (Env.E A).grading m₀)
    (huf : u * Env.pt A eL eR = u) :
    (∀ m, sandMap φ d θ u (op eL • m) = sandMap φ d θ u m) ∧
    (∀ m, op (φ.toAlgebraHom eR) • sandMap φ d θ u m = sandMap φ d θ u m) := by
  have hkey : ∀ m, op (φ.toAlgebraHom eR) • sandMap φ d θ u (op eL • m) = sandMap φ d θ u m := fun m ↦ by
    conv_rhs => rw [← huf]
    rw [sandMap_mul φ d θ hu, sandMap_pt_of_mem φ _ _ heL_m, zero_mul, Int.negOnePow_zero,
      Units.val_one, one_zsmul]
  have hR : ∀ m, op (φ.toAlgebraHom eR) • sandMap φ d θ u m = sandMap φ d θ u m := fun m ↦ by
    rw [← hkey m, ← mul_smul, ← op_mul, ← map_mul, heR_i]
  exact ⟨fun m ↦ by rw [← hR (op eL • m), hkey m], hR⟩

lemma sandMap_add_map {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (d : ℤ) (θ₁ θ₂ : M.M →ₗ[R] N.M) (u : (Env.E A).A) :
    sandMap φ d (θ₁ + θ₂) u = sandMap φ d θ₁ u + sandMap φ d θ₂ u := by
  ext m
  induction u using Env.induction_pt A generalizing m with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h1 h2 =>
    rw [map_add, LinearMap.add_apply, h1 m, h2 m, map_add, map_add]
    simp only [LinearMap.sub_apply, LinearMap.add_apply]; abel
  | hpt _ _ r s _ _ => simp only [sandMap_pt, LinearMap.add_apply, smul_add]

lemma sandMap_sub_map {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    (d : ℤ) (θ₁ θ₂ : M.M →ₗ[R] N.M) (u : (Env.E A).A) :
    sandMap φ d (θ₁ - θ₂) u = sandMap φ d θ₁ u - sandMap φ d θ₂ u := by
  ext m
  induction u using Env.induction_pt A generalizing m with
  | h0 => simp [map_zero]
  | hadd u₁ u₂ h1 h2 =>
    rw [map_add, LinearMap.add_apply, h1 m, h2 m, map_add, map_add]
    simp only [LinearMap.sub_apply, LinearMap.add_apply]; abel
  | hpt _ _ r s _ _ => simp only [sandMap_pt, LinearMap.sub_apply, smul_sub]

lemma sandMap_sum_map {A B : DifferentialGradedAlgebra.{0, 0} R} (φ : A.Hom B)
    {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
    {κ : Type*} (s : Finset κ) (d : ℤ) (θ : κ → M.M →ₗ[R] N.M) (u : (Env.E A).A) :
    sandMap φ d (∑ i ∈ s, θ i) u = ∑ i ∈ s, sandMap φ d (θ i) u := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext m
    induction u using Env.induction_pt A generalizing m with
    | h0 => simp
    | hadd _ _ h1 h2 =>
      rw [map_add, LinearMap.add_apply, h1 m, h2 m]; simp
    | hpt _ _ _ _ _ _ => simp [sandMap_pt]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, sandMap_add_map, ih]

/-- Pure abelian-group 5-lemma (no diagram-chasing boilerplate). -/
private lemma abGroup_five_lemma
    {A₀ A₁ A₂ A₃ A₄ B₀ B₁ B₂ B₃ B₄ : Type*}
    [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄]
    [AddCommGroup B₀] [AddCommGroup B₁] [AddCommGroup B₂] [AddCommGroup B₃] [AddCommGroup B₄]
    {a₀ : A₁ → A₀} {a₁ : A₂ → A₁} {a₂ : A₃ → A₂} {a₃ : A₄ → A₃}
    {b₀ : B₁ → B₀} {b₁ : B₂ → B₁} {b₂ : B₃ → B₂} {b₃ : B₄ → B₃}
    {φ₀ : A₀ → B₀} {φ₁ : A₁ → B₁} {φ₂ : A₂ → B₂} {φ₃ : A₃ → B₃} {φ₄ : A₄ → B₄}
    (hφ₀_0 : φ₀ 0 = 0) (hφ₂_add : ∀ x y, φ₂ (x + y) = φ₂ x + φ₂ y)
    (hφ₂_sub : ∀ x y, φ₂ (x - y) = φ₂ x - φ₂ y)
    (ha₁_0 : a₁ 0 = 0) (hb₁_0 : b₁ 0 = 0) (hb₁_sub : ∀ x y, b₁ (x - y) = b₁ x - b₁ y)
    (hb₂_0 : b₂ 0 = 0) (hb₀_b₁ : ∀ y, b₀ (b₁ y) = 0) (ha₂_a₃ : ∀ w, a₂ (a₃ w) = 0)
    (ha_ex₁ : ∀ u, a₀ u = 0 → ∃ x, u = a₁ x)
    (ha_ex₂ : ∀ x, a₁ x = 0 → ∃ y, x = a₂ y)
    (hb_ex₂ : ∀ y, b₁ y = 0 → ∃ z, y = b₂ z)
    (hb_ex₃ : ∀ z, b₂ z = 0 → ∃ w, z = b₃ w)
    (hc₀ : ∀ u, φ₀ (a₀ u) = b₀ (φ₁ u))
    (hc₁ : ∀ x, φ₁ (a₁ x) = b₁ (φ₂ x))
    (hc₂ : ∀ y, φ₂ (a₂ y) = b₂ (φ₃ y))
    (hc₃ : ∀ w, φ₃ (a₃ w) = b₃ (φ₄ w))
    (h0_inj : Function.Injective φ₀) (h1_bij : Function.Bijective φ₁)
    (h3_bij : Function.Bijective φ₃) (h4_surj : Function.Surjective φ₄) :
    Function.Bijective φ₂ := by
  have hφ₂_0 : φ₂ 0 = 0 := by have := hφ₂_sub 0 0; simpa using this
  have hφ₁_0 : φ₁ 0 = 0 := by rw [← ha₁_0, hc₁, hφ₂_0, hb₁_0]
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
  · have h0 : φ₂ (x₁ - x₂) = 0 := by rw [hφ₂_sub, hx, sub_self]
    have ha1 : a₁ (x₁ - x₂) = 0 := h1_bij.1 (by rw [hc₁, h0, hb₁_0, hφ₁_0])
    obtain ⟨y, hy⟩ := ha_ex₂ (x₁ - x₂) ha1
    have hb2 : b₂ (φ₃ y) = 0 := by rw [← hc₂, ← hy, h0]
    obtain ⟨z, hz⟩ := hb_ex₃ (φ₃ y) hb2
    obtain ⟨w, rfl⟩ := h4_surj z
    have hyw : y = a₃ w := h3_bij.1 (hz.trans (hc₃ w).symm)
    exact sub_eq_zero.mp (hy.trans (by rw [hyw, ha₂_a₃]))
  · obtain ⟨u, hu⟩ := h1_bij.2 (b₁ y)
    have ha0 : a₀ u = 0 := h0_inj (by rw [hc₀, hu, hb₀_b₁, hφ₀_0])
    obtain ⟨x, rfl⟩ := ha_ex₁ u ha0
    have hb1 : b₁ (y - φ₂ x) = 0 := by rw [hb₁_sub, ← hu, hc₁, sub_self]
    obtain ⟨z, hz⟩ := hb_ex₂ (y - φ₂ x) hb1
    obtain ⟨w, rfl⟩ := h3_bij.2 z
    exact ⟨x + a₂ w, by rw [hφ₂_add, hc₂, ← hz, add_sub_cancel]⟩

private lemma fte_shift_one_d {A : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A) (x : X.M) : (shift X 1).d x = -X.d x := by
  simp [shift_d, Int.negOnePow_one, Units.smul_def]; rfl

private lemma fte_shift_neg_one_d {A : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A) (x : X.M) : (shift X (-1)).d x = -X.d x := by
  simp [shift_d, Int.negOnePow_neg, Int.negOnePow_one, Units.smul_def]; rfl

/-- Shift-by-`1` equivalence between `X.shift 1 ⟶ N` and `X ⟶ N.shift (-1)` in `K(A)`. -/
private def dgModShift1ToNeg1 {A : DifferentialGradedAlgebra.{0, 0} R}
    {X N : DifferentialGradedModule.{0, 0, 0} A} (g : shift X 1 ⟶ N) : X ⟶ shift N (-1) where
  toFun := g.toFun
  map_smul := g.map_smul
  map_grading p x hx := g.map_grading (p - 1) x (X.mem_grading_congr (by omega) hx)
  map_d := LinearMap.ext fun x ↦ by
    have h := LinearMap.congr_fun g.map_d x
    simp only [LinearMap.comp_apply, fte_shift_one_d, map_neg] at h
    change g.toFun (X.d x) = (shift N (-1)).d (g.toFun x)
    rw [fte_shift_neg_one_d]
    exact neg_eq_iff_eq_neg.mp h

private def dgModNeg1ToShift1 {A : DifferentialGradedAlgebra.{0, 0} R}
    {X N : DifferentialGradedModule.{0, 0, 0} A} (g : X ⟶ shift N (-1)) : shift X 1 ⟶ N where
  toFun := g.toFun
  map_smul := g.map_smul
  map_grading p x hx := N.mem_grading_congr (by omega) (g.map_grading (p + 1) x hx)
  map_d := LinearMap.ext fun x ↦ by
    have h := LinearMap.congr_fun g.map_d x
    simp only [LinearMap.comp_apply, fte_shift_neg_one_d] at h
    change g.toFun ((shift X 1).d x) = N.d (g.toFun x)
    rw [fte_shift_one_d, map_neg, h, neg_neg]

private def dgModHomotopyShift1 {A : DifferentialGradedAlgebra.{0, 0} R}
    {X N : DifferentialGradedModule.{0, 0, 0} A} {g₁ g₂ : shift X 1 ⟶ N} (H : Homotopy g₁ g₂) :
    Homotopy (dgModShift1ToNeg1 g₁) (dgModShift1ToNeg1 g₂) where
  toLinearMap := -H.toLinearMap
  map_grading p x hx := N.mem_grading_congr (by omega)
    (neg_mem (H.map_grading (p - 1) x (X.mem_grading_congr (by omega) hx)))
  homotopy_eq x := by
    have h := H.homotopy_eq x
    simp only [fte_shift_one_d, map_neg] at h
    change (show N.M from g₁.toFun x) - (show N.M from g₂.toFun x) =
      (show N.M from (shift N (-1)).d (-H.toLinearMap x)) + (-H.toLinearMap (X.d x))
    rw [fte_shift_neg_one_d, map_neg, neg_neg]
    exact h

private def dgModHomotopyNeg1 {A : DifferentialGradedAlgebra.{0, 0} R}
    {X N : DifferentialGradedModule.{0, 0, 0} A} {g₁ g₂ : X ⟶ shift N (-1)} (H : Homotopy g₁ g₂) :
    Homotopy (dgModNeg1ToShift1 g₁) (dgModNeg1ToShift1 g₂) where
  toLinearMap := -H.toLinearMap
  map_grading p x hx := N.mem_grading_congr (by omega) (neg_mem (H.map_grading (p + 1) x hx))
  homotopy_eq x := by
    have h := H.homotopy_eq x
    change (show N.M from g₁.toFun x) - (show N.M from g₂.toFun x) =
      (show N.M from (shift N (-1)).d (H.toLinearMap x)) + (show N.M from H.toLinearMap (X.d x)) at h
    rw [fte_shift_neg_one_d] at h
    change (show N.M from g₁.toFun x) - (show N.M from g₂.toFun x) =
      N.d (show N.M from -H.toLinearMap x) + (show N.M from -H.toLinearMap ((shift X 1).d x))
    rw [fte_shift_one_d,
      show (show N.M from -H.toLinearMap (-X.d x)) = H.toLinearMap (X.d x) from by rw [map_neg]; exact neg_neg _,
      show N.d (show N.M from -H.toLinearMap x) = -N.d (H.toLinearMap x) from map_neg N.d _]
    exact h

/-- `mappingConeTriangle f` is distinguished in `HomotopyCategory A`. -/
private lemma fte_mappingConeTriangle_dist {A : DifferentialGradedAlgebra.{0, 0} R}
    {K L : DifferentialGradedModule.{0, 0, 0} A} (f : K ⟶ L) :
    mappingConeTriangle f ∈ distTriang (HomotopyCategory A) := by
  obtain ⟨L', M', f', g', hfg', _, _, e_cone, _, _⟩ :=
    exists_associatedTriangle_iso_mappingConeTriangle f
  exact isomorphic_distinguished _ (associatedTriangle_mem_distTriang A f' g' hfg') _ e_cone.symm

/-- Bijectivity of `u ↦ D_B f ≫ (derivedRestriction ψ) u` on derived homs into `D_T N`. -/
private def restrictPrecomp {B T : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom T)
    {XB : DifferentialGradedModule.{0, 0, 0} B} {XT N : DifferentialGradedModule.{0, 0, 0} T}
    (f : XB ⟶ restrictScalars ψ XT)
    (u : (toDerivedCategory' T).obj XT ⟶ (toDerivedCategory' T).obj N) :
    (toDerivedCategory' B).obj XB ⟶ (toDerivedCategory' B).obj (restrictScalars ψ N) :=
  (toDerivedCategory' B).map f ≫ (derivedRestrictionObjIso ψ XT).inv ≫
    (derivedRestriction ψ).map u ≫ (derivedRestrictionObjIso ψ N).hom

private lemma restrictPrecomp_map {B T : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom T)
    {XB : DifferentialGradedModule.{0, 0, 0} B} {XT N : DifferentialGradedModule.{0, 0, 0} T}
    (f : XB ⟶ restrictScalars ψ XT) (u : XT ⟶ N) :
    restrictPrecomp ψ f ((toDerivedCategory' T).map u) =
      (toDerivedCategory' B).map (f ≫ (restrictScalarsFunctor ψ).map u) := by
  dsimp only [restrictPrecomp]
  have hnat1 := (derivedRestrictionFactorization ψ).inv.naturality ((toHomotopyCategory T).map u)
  have hnat2 := (restrictScalarsHomotopyFunctorIso ψ).inv.naturality u
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat1 hnat2
  have h1 : (derivedRestrictionObjIso ψ XT).inv ≫
      (derivedRestriction ψ).map ((toDerivedCategory' T).map u) ≫
      (derivedRestrictionObjIso ψ N).hom =
      (toDerivedCategory' B).map ((restrictScalarsFunctor ψ).map u) := by
    dsimp only [derivedRestrictionObjIso, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_inv,
      Functor.mapIso_hom]
    have hmid : (derivedRestrictionFactorization ψ).inv.app ((toHomotopyCategory T).obj XT) ≫
        (derivedRestriction ψ).map ((quasiIsomorphisms' T).Q.map ((toHomotopyCategory T).map u)) ≫
        (derivedRestrictionFactorization ψ).hom.app ((toHomotopyCategory T).obj N) =
        (quasiIsomorphisms' B).Q.map ((restrictScalarsHomotopyFunctor ψ).map ((toHomotopyCategory T).map u)) := by
      rw [← Category.assoc, hnat1.symm, Category.assoc, Iso.inv_hom_id_app]; exact Category.comp_id _
    have hstep : ((derivedRestrictionFactorization ψ).app ((toHomotopyCategory T).obj XT)).inv ≫
        (derivedRestriction ψ).map ((toDerivedCategory' T).map u) ≫
        ((derivedRestrictionFactorization ψ).app ((toHomotopyCategory T).obj N)).hom ≫
        (quasiIsomorphisms' B).Q.map ((restrictScalarsHomotopyFunctorIso ψ).app N).hom =
        (quasiIsomorphisms' B).Q.map ((restrictScalarsHomotopyFunctor ψ).map ((toHomotopyCategory T).map u)) ≫
        (quasiIsomorphisms' B).Q.map ((restrictScalarsHomotopyFunctorIso ψ).app N).hom := by
      simp only [← Category.assoc]; exact congrArg (· ≫ _) (by simpa [Category.assoc] using hmid)
    have hnat2' : ((restrictScalarsHomotopyFunctorIso ψ).app XT).inv ≫
        (restrictScalarsHomotopyFunctor ψ).map ((toHomotopyCategory T).map u) =
        (toHomotopyCategory B).map ((restrictScalarsFunctor ψ).map u) ≫
        ((restrictScalarsHomotopyFunctorIso ψ).app N).inv := hnat2.symm
    rw [Category.assoc ((quasiIsomorphisms' B).Q.map _), hstep, ← Category.assoc, ← Functor.map_comp,
      hnat2', Functor.map_comp, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
    rfl
  rw [h1, ← Functor.map_comp]

private lemma restrictPrecomp_add {B T : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom T)
    {XB : DifferentialGradedModule.{0, 0, 0} B} {XT N : DifferentialGradedModule.{0, 0, 0} T}
    (f : XB ⟶ restrictScalars ψ XT)
    (u v : (toDerivedCategory' T).obj XT ⟶ (toDerivedCategory' T).obj N) :
    restrictPrecomp ψ f (u + v) = restrictPrecomp ψ f u + restrictPrecomp ψ f v := by
  simp [restrictPrecomp]

private lemma restrictPrecomp_sub {B T : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom T)
    {XB : DifferentialGradedModule.{0, 0, 0} B} {XT N : DifferentialGradedModule.{0, 0, 0} T}
    (f : XB ⟶ restrictScalars ψ XT)
    (u v : (toDerivedCategory' T).obj XT ⟶ (toDerivedCategory' T).obj N) :
    restrictPrecomp ψ f (u - v) = restrictPrecomp ψ f u - restrictPrecomp ψ f v := by
  simp [restrictPrecomp]

private lemma restrictPrecomp_zero {B T : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom T)
    {XB : DifferentialGradedModule.{0, 0, 0} B} {XT N : DifferentialGradedModule.{0, 0, 0} T}
    (f : XB ⟶ restrictScalars ψ XT) :
    restrictPrecomp ψ f (0 : (toDerivedCategory' T).obj XT ⟶ (toDerivedCategory' T).obj N) = 0 := by
  simp [restrictPrecomp]

private lemma restrictPrecomp_comp_strict {B T : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom T)
    {XB YB : DifferentialGradedModule.{0, 0, 0} B} {XT YT N : DifferentialGradedModule.{0, 0, 0} T}
    (fX : XB ⟶ restrictScalars ψ XT) (fY : YB ⟶ restrictScalars ψ YT)
    (gB : XB ⟶ YB) (gT : XT ⟶ YT)
    (hsq : gB ≫ fY = fX ≫ (restrictScalarsFunctor ψ).map gT)
    (u : (toDerivedCategory' T).obj YT ⟶ (toDerivedCategory' T).obj N) :
    restrictPrecomp ψ fX ((toDerivedCategory' T).map gT ≫ u) =
      (toDerivedCategory' B).map gB ≫ restrictPrecomp ψ fY u := by
  dsimp only [restrictPrecomp]
  rw [Functor.map_comp]
  have h1 := restrictPrecomp_map ψ fX gT
  dsimp only [restrictPrecomp] at h1
  rw [← hsq, Functor.map_comp] at h1
  calc (toDerivedCategory' B).map fX ≫ (derivedRestrictionObjIso ψ XT).inv ≫
        ((derivedRestriction ψ).map ((toDerivedCategory' T).map gT) ≫
        (derivedRestriction ψ).map u) ≫ (derivedRestrictionObjIso ψ N).hom
      = ((toDerivedCategory' B).map fX ≫ (derivedRestrictionObjIso ψ XT).inv ≫
          (derivedRestriction ψ).map ((toDerivedCategory' T).map gT) ≫
          (derivedRestrictionObjIso ψ YT).hom) ≫
          (derivedRestrictionObjIso ψ YT).inv ≫
          (derivedRestriction ψ).map u ≫ (derivedRestrictionObjIso ψ N).hom := by simp
    _ = ((toDerivedCategory' B).map gB ≫ (toDerivedCategory' B).map fY) ≫
          (derivedRestrictionObjIso ψ YT).inv ≫
          (derivedRestriction ψ).map u ≫ (derivedRestrictionObjIso ψ N).hom := by rw [h1]
    _ = _ := by simp [Category.assoc]

/-- Canonical isomorphism `(toDerivedCategory' A).obj (X.shift k) ≅ ((toDerivedCategory' A).obj X)⟦k⟧`. -/
private def toDerivedShiftIso {A : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A) (k : ℤ) :
    (toDerivedCategory' A).obj (X.shift k) ≅ ((toDerivedCategory' A).obj X)⟦k⟧ :=
  (quasiIsomorphisms' A).Q.mapIso
    (((CategoryTheory.Quotient.functor (homotopyRel A)).commShiftIso k).app X) ≪≫
    ((quasiIsomorphisms' A).Q.commShiftIso k).app ((toHomotopyCategory A).obj X)

private lemma toDerivedShiftIso_hom_eq {A : DifferentialGradedAlgebra.{0, 0} R}
    (X : DifferentialGradedModule.{0, 0, 0} A) (k : ℤ) :
    (toDerivedShiftIso X k).hom =
      (quasiIsomorphisms' A).Q.map
        (eqToHom (CategoryTheory.Quotient.functor_obj_shift (homotopyRel A) ℤ X k).symm) ≫
      ((quasiIsomorphisms' A).Q.commShiftIso k).hom.app ((toHomotopyCategory A).obj X) := by
  dsimp only [toDerivedShiftIso, Iso.trans_hom, Functor.mapIso_hom]
  congr 1; apply congrArg (quasiIsomorphisms' A).Q.map
  with_unfolding_all rfl

private lemma toDerivedShiftIso_naturality {A : DifferentialGradedAlgebra.{0, 0} R}
    {X Y : DifferentialGradedModule.{0, 0, 0} A} (f : X ⟶ Y) (k : ℤ) :
    (toDerivedCategory' A).map (shiftMap f k) ≫ (toDerivedShiftIso Y k).hom =
      (toDerivedShiftIso X k).hom ≫ ((toDerivedCategory' A).map f)⟦k⟧' := by
  dsimp only [toDerivedShiftIso, Iso.trans_hom, Functor.mapIso_hom]
  have h1 := ((CategoryTheory.Quotient.functor (homotopyRel A)).commShiftIso k).hom.naturality f
  have h2 := ((quasiIsomorphisms' A).Q.commShiftIso k).hom.naturality ((toHomotopyCategory A).map f)
  dsimp only [Functor.comp_map] at h1 h2
  have h1' : (toHomotopyCategory A).map (shiftMap f k) ≫
      (((CategoryTheory.Quotient.functor (homotopyRel A)).commShiftIso k).hom.app Y) =
      (((CategoryTheory.Quotient.functor (homotopyRel A)).commShiftIso k).hom.app X) ≫
      ((toHomotopyCategory A).map f)⟦k⟧' := h1
  rw [← Category.assoc]
  change ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map (shiftMap f k)) ≫
      (quasiIsomorphisms' A).Q.map (((CategoryTheory.Quotient.functor (homotopyRel A)).commShiftIso k).hom.app Y)) ≫
      ((quasiIsomorphisms' A).Q.commShiftIso k).hom.app ((toHomotopyCategory A).obj Y) = _
  rw [← Functor.map_comp, h1', Functor.map_comp, Category.assoc, h2, ← Category.assoc]; rfl

private lemma toDerived_surj_of_kProj {A : DifferentialGradedAlgebra.{0, 0} R}
    {P N : DifferentialGradedModule.{0, 0, 0} A} (hP : kProj A P)
    (u : (toDerivedCategory' A).obj P ⟶ (toDerivedCategory' A).obj N) :
    ∃ u₀ : P ⟶ N, (toDerivedCategory' A).map u₀ = u := by
  obtain ⟨uK, huK⟩ := (bijective_q_map_of_leftOrthogonal hP ((toHomotopyCategory A).obj N)).2 u
  obtain ⟨u₀, rfl⟩ := (toHomotopyCategory A).map_surjective uK
  exact ⟨u₀, huK⟩

private lemma toDerived_eq_iff_homotopic {A : DifferentialGradedAlgebra.{0, 0} R}
    {P N : DifferentialGradedModule.{0, 0, 0} A} (hP : kProj A P) (u₁ u₂ : P ⟶ N) :
    (toDerivedCategory' A).map u₁ = (toDerivedCategory' A).map u₂ ↔ Homotopic u₁ u₂ := by
  constructor
  · intro h
    exact (Quotient.functor_map_eq_iff (homotopyRel A) u₁ u₂).1
      ((bijective_q_map_of_leftOrthogonal hP ((toHomotopyCategory A).obj N)).1 h)
  · intro h
    exact congrArg (quasiIsomorphisms' A).Q.map
      ((Quotient.functor_map_eq_iff (homotopyRel A) u₁ u₂).2 h)

/-- Shift-by-`1` preserves bijectivity of `restrictPrecomp` when sources are `kProj` (up to QI). -/
private lemma bijective_restrictPrecomp_shift1 {B T : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom T)
    {XB : DifferentialGradedModule.{0, 0, 0} B} {XT : DifferentialGradedModule.{0, 0, 0} T}
    (f : XB ⟶ restrictScalars ψ XT)
    (PB : DifferentialGradedModule.{0, 0, 0} B) (pB : PB ⟶ XB)
    (hpB_qi : IsIso ((toDerivedCategory' B).map pB)) (hPB : kProj B PB)
    (hXT : kProj T XT)
    (hbij : ∀ N : DifferentialGradedModule.{0, 0, 0} T,
      Function.Bijective (restrictPrecomp ψ f (N := N)))
    (N : DifferentialGradedModule.{0, 0, 0} T) :
    let f1 : shift XB 1 ⟶ restrictScalars ψ (shift XT 1) :=
      { toFun := f.toFun, map_smul := f.map_smul, map_grading := fun p x hx ↦ f.map_grading (p + 1) x hx
        map_d := LinearMap.ext fun x ↦ by
          change f.toFun ((shift XB 1).d x) = (shift XT 1).d (f.toFun x)
          rw [fte_shift_one_d, fte_shift_one_d, map_neg, show f.toFun (XB.d x) = XT.d (f.toFun x) from
            LinearMap.congr_fun f.map_d x] }
    Function.Bijective (restrictPrecomp ψ f1 (N := N)) := by
  intro f1
  have hPB1 : kProj B (PB.shift 1) := kProj_shift hPB 1
  have hXT1 : kProj T (XT.shift 1) := kProj_shift hXT 1
  let pB1 : PB.shift 1 ⟶ XB.shift 1 := shiftMap pB 1
  have hpB1_qi : IsIso ((toDerivedCategory' B).map pB1) := by
    have hnat := toDerivedShiftIso_naturality pB 1
    have h2 : (toDerivedCategory' B).map pB1 =
        (toDerivedShiftIso PB 1).hom ≫ ((toDerivedCategory' B).map pB)⟦(1 : ℤ)⟧' ≫
        (toDerivedShiftIso XB 1).inv := by rw [← Category.assoc, ← hnat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [h2]; infer_instance
  let eNR : shift (restrictScalars ψ N) (-1) ≅ restrictScalars ψ (shift N (-1)) :=
    dgModIsoOfEquiv
      { toFun := LinearMap.id, map_smul := fun _ _ ↦ rfl
        map_grading := fun _ _ hx ↦ hx
        map_d := rfl }
      LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
  constructor
  · intro u₁ u₂ hu
    obtain ⟨u₁, rfl⟩ := toDerived_surj_of_kProj hXT1 u₁
    obtain ⟨u₂, rfl⟩ := toDerived_surj_of_kProj hXT1 u₂
    rw [restrictPrecomp_map, restrictPrecomp_map] at hu
    have hp : (toDerivedCategory' B).map (pB1 ≫ f1 ≫ (restrictScalarsFunctor ψ).map u₁) =
        (toDerivedCategory' B).map (pB1 ≫ f1 ≫ (restrictScalarsFunctor ψ).map u₂) := by
      simp only [Functor.map_comp, hu]
    obtain ⟨H⟩ := (toDerived_eq_iff_homotopic hPB1 _ _).mp hp
    let H' : Homotopy
        ((pB ≫ f ≫ (restrictScalarsFunctor ψ).map (dgModShift1ToNeg1 u₁)))
        ((pB ≫ f ≫ (restrictScalarsFunctor ψ).map (dgModShift1ToNeg1 u₂))) :=
      { toLinearMap := (dgModHomotopyShift1 H).toLinearMap
        map_grading := (dgModHomotopyShift1 H).map_grading
        homotopy_eq := (dgModHomotopyShift1 H).homotopy_eq }
    have hq' := (toDerived_eq_iff_homotopic hPB _ _).mpr ⟨H'⟩
    simp only [Functor.map_comp] at hq'
    have hq'' : restrictPrecomp ψ f ((toDerivedCategory' T).map (dgModShift1ToNeg1 u₁)) =
        restrictPrecomp ψ f ((toDerivedCategory' T).map (dgModShift1ToNeg1 u₂)) := by
      rw [restrictPrecomp_map, restrictPrecomp_map]
      exact (cancel_epi ((toDerivedCategory' B).map pB)).mp (by simpa [Functor.map_comp] using hq')
    obtain ⟨HT⟩ := (toDerived_eq_iff_homotopic hXT _ _).mp ((hbij (shift N (-1))).1 hq'')
    exact (toDerived_eq_iff_homotopic hXT1 _ _).mpr ⟨dgModHomotopyNeg1 HT⟩
  · intro v
    obtain ⟨v₀, hv₀⟩ := toDerived_surj_of_kProj hPB1 ((toDerivedCategory' B).map pB1 ≫ v)
    let v₀' : PB ⟶ restrictScalars ψ (shift N (-1)) :=
      { toFun := (dgModShift1ToNeg1 v₀).toFun
        map_smul := (dgModShift1ToNeg1 v₀).map_smul
        map_grading := (dgModShift1ToNeg1 v₀).map_grading
        map_d := (dgModShift1ToNeg1 v₀).map_d }
    obtain ⟨u', hu'⟩ := (hbij (shift N (-1))).2
      (inv ((toDerivedCategory' B).map pB) ≫ (toDerivedCategory' B).map v₀')
    obtain ⟨u₀', rfl⟩ := toDerived_surj_of_kProj hXT u'
    rw [restrictPrecomp_map] at hu'
    have hpu : (toDerivedCategory' B).map (pB ≫ f ≫ (restrictScalarsFunctor ψ).map u₀') =
        (toDerivedCategory' B).map v₀' := by
      rw [Functor.map_comp, hu', IsIso.hom_inv_id_assoc]
    obtain ⟨H⟩ := (toDerived_eq_iff_homotopic hPB _ _).mp hpu
    let H1 : Homotopy (pB1 ≫ f1 ≫ (restrictScalarsFunctor ψ).map (dgModNeg1ToShift1 u₀')) v₀ :=
      { toLinearMap := -H.toLinearMap
        map_grading := fun p x hx ↦ N.mem_grading_congr (by omega) (neg_mem (H.map_grading (p + 1) x hx))
        homotopy_eq := fun x ↦ by
          have hh := H.homotopy_eq x
          change (show N.M from u₀'.toFun (f.toFun (pB.toFun x))) - (show N.M from v₀.toFun x) =
            (show N.M from (shift N (-1)).d (H.toLinearMap x)) + (show N.M from H.toLinearMap (PB.d x)) at hh
          rw [fte_shift_neg_one_d] at hh
          change (show N.M from u₀'.toFun (f.toFun (pB.toFun x))) - (show N.M from v₀.toFun x) =
            N.d (show N.M from -H.toLinearMap x) + (show N.M from -H.toLinearMap ((PB.shift 1).d x))
          rw [fte_shift_one_d,
            show (show N.M from -H.toLinearMap (-PB.d x)) = H.toLinearMap (PB.d x) from by rw [map_neg]; exact neg_neg _,
            show N.d (show N.M from -H.toLinearMap x) = -N.d (H.toLinearMap x) from map_neg N.d _]
          exact hh }
    refine ⟨(toDerivedCategory' T).map (dgModNeg1ToShift1 u₀'), ?_⟩
    rw [restrictPrecomp_map]
    refine (cancel_epi ((toDerivedCategory' B).map pB1)).mp ?_
    rw [← Functor.map_comp, ← hv₀]
    exact (toDerived_eq_iff_homotopic hPB1 _ _).mpr ⟨H1⟩

/-- Five-lemma for `restrictPrecomp` on a morphism of mapping cones. -/
private lemma bijective_restrictPrecomp_cone {B T : DifferentialGradedAlgebra.{0, 0} R} (ψ : B.Hom T)
    {KB LB : DifferentialGradedModule.{0, 0, 0} B} (αB : KB ⟶ LB)
    {KT LT : DifferentialGradedModule.{0, 0, 0} T} (αT : KT ⟶ LT)
    (f₁ : KB ⟶ restrictScalars ψ KT) (f₂ : LB ⟶ restrictScalars ψ LT)
    (hsq : αB ≫ f₂ = f₁ ≫ (restrictScalarsFunctor ψ).map αT)
    (PK : DifferentialGradedModule.{0, 0, 0} B) (pK : PK ⟶ KB)
    (hpK_qi : IsIso ((toDerivedCategory' B).map pK)) (hPK : kProj B PK)
    (PL : DifferentialGradedModule.{0, 0, 0} B) (pL : PL ⟶ LB)
    (hpL_qi : IsIso ((toDerivedCategory' B).map pL)) (hPL : kProj B PL)
    (hKT : kProj T KT) (hLT : kProj T LT)
    (hf₁ : ∀ N : DifferentialGradedModule.{0, 0, 0} T,
      Function.Bijective (restrictPrecomp ψ f₁ (N := N)))
    (hf₂ : ∀ N : DifferentialGradedModule.{0, 0, 0} T,
      Function.Bijective (restrictPrecomp ψ f₂ (N := N)))
    (N : DifferentialGradedModule.{0, 0, 0} T) :
    let f₃ : coneModule αB ⟶ restrictScalars ψ (coneModule αT) :=
      { toFun := f₂.toFun.prodMap f₁.toFun
        map_smul := fun ⟨l, k⟩ b ↦ Prod.ext (f₂.map_smul l b) (f₁.map_smul k b)
        map_grading := fun p ⟨l, k⟩ hlk ↦
          (coneGrading_mem p _).mpr ⟨f₂.map_grading p l ((coneGrading_mem p _).mp hlk).1,
            f₁.map_grading (p + 1) k ((coneGrading_mem p _).mp hlk).2⟩
        map_d := LinearMap.ext fun ⟨l, k⟩ ↦ Prod.ext
          (by
            change f₂.toFun (LB.d l + αB.toFun k) = LT.d (f₂.toFun l) + αT.toFun (f₁.toFun k)
            rw [map_add, show f₂.toFun (LB.d l) = LT.d (f₂.toFun l) from LinearMap.congr_fun f₂.map_d l,
              show f₂.toFun (αB.toFun k) = αT.toFun (f₁.toFun k) from
                LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hsq) k])
          (by
            change f₁.toFun (-KB.d k) = -KT.d (f₁.toFun k)
            rw [map_neg, show f₁.toFun (KB.d k) = KT.d (f₁.toFun k) from LinearMap.congr_fun f₁.map_d k]) }
    Function.Bijective (restrictPrecomp ψ f₃ (N := N)) := by
  intro f₃
  let f₁1 : shift KB 1 ⟶ restrictScalars ψ (shift KT 1) :=
    { toFun := f₁.toFun, map_smul := f₁.map_smul, map_grading := fun p x hx ↦ f₁.map_grading (p + 1) x hx
      map_d := LinearMap.ext fun x ↦ by
        change f₁.toFun ((shift KB 1).d x) = (shift KT 1).d (f₁.toFun x)
        rw [fte_shift_one_d, fte_shift_one_d, map_neg,
          show f₁.toFun (KB.d x) = KT.d (f₁.toFun x) from LinearMap.congr_fun f₁.map_d x] }
  let f₂1 : shift LB 1 ⟶ restrictScalars ψ (shift LT 1) :=
    { toFun := f₂.toFun, map_smul := f₂.map_smul, map_grading := fun p x hx ↦ f₂.map_grading (p + 1) x hx
      map_d := LinearMap.ext fun x ↦ by
        change f₂.toFun ((shift LB 1).d x) = (shift LT 1).d (f₂.toFun x)
        rw [fte_shift_one_d, fte_shift_one_d, map_neg,
          show f₂.toFun (LB.d x) = LT.d (f₂.toFun x) from LinearMap.congr_fun f₂.map_d x] }
  have hTB : (quasiIsomorphisms' B).Q.mapTriangle.obj (mappingConeTriangle αB) ∈
      distTriang (derivedCategory' B) :=
    (quasiIsomorphisms' B).Q.map_distinguished _ (fte_mappingConeTriangle_dist αB)
  have hTT : (quasiIsomorphisms' T).Q.mapTriangle.obj (mappingConeTriangle αT) ∈
      distTriang (derivedCategory' T) :=
    (quasiIsomorphisms' T).Q.map_distinguished _ (fte_mappingConeTriangle_dist αT)
  have hmor₃_B : ((quasiIsomorphisms' B).Q.mapTriangle.obj (mappingConeTriangle αB)).mor₃ =
      (toDerivedCategory' B).map (-coneProjection αB) ≫ (toDerivedShiftIso KB 1).hom := by
    rw [toDerivedShiftIso_hom_eq]; simp [mappingConeTriangle, toDerivedCategory']
  have hmor₃_T : ((quasiIsomorphisms' T).Q.mapTriangle.obj (mappingConeTriangle αT)).mor₃ =
      (toDerivedCategory' T).map (-coneProjection αT) ≫ (toDerivedShiftIso KT 1).hom := by
    rw [toDerivedShiftIso_hom_eq]; simp [mappingConeTriangle, toDerivedCategory']
  refine abGroup_five_lemma
    (a₀ := fun u ↦ (toDerivedCategory' T).map αT ≫ u)
    (a₁ := fun x ↦ (toDerivedCategory' T).map (coneInclusion αT) ≫ x)
    (a₂ := fun y ↦ (toDerivedCategory' T).map (-coneProjection αT) ≫ y)
    (a₃ := fun w ↦ (toDerivedCategory' T).map (shiftMap αT 1) ≫ w)
    (b₀ := fun u ↦ (toDerivedCategory' B).map αB ≫ u)
    (b₁ := fun x ↦ (toDerivedCategory' B).map (coneInclusion αB) ≫ x)
    (b₂ := fun y ↦ (toDerivedCategory' B).map (-coneProjection αB) ≫ y)
    (b₃ := fun w ↦ (toDerivedCategory' B).map (shiftMap αB 1) ≫ w)
    (φ₀ := restrictPrecomp ψ f₁ (N := N))
    (φ₁ := restrictPrecomp ψ f₂ (N := N))
    (φ₂ := restrictPrecomp ψ f₃ (N := N))
    (φ₃ := restrictPrecomp ψ f₁1 (N := N))
    (φ₄ := restrictPrecomp ψ f₂1 (N := N))
    (restrictPrecomp_zero ψ f₁) (restrictPrecomp_add ψ f₃) (restrictPrecomp_sub ψ f₃)
    (Limits.comp_zero) (Limits.comp_zero) (fun _ _ ↦ Preadditive.comp_sub _ _ _)
    (Limits.comp_zero)
    (fun y ↦ by
      rw [← Category.assoc]
      have hz := comp_distTriang_mor_zero₁₂ _ hTB
      change ((toDerivedCategory' B).map αB ≫ (toDerivedCategory' B).map (coneInclusion αB)) ≫ y = 0
      rw [show (toDerivedCategory' B).map αB ≫ (toDerivedCategory' B).map (coneInclusion αB) = 0 from hz,
        Limits.zero_comp])
    (fun w ↦ by
      rw [← Category.assoc]
      have hnat := toDerivedShiftIso_naturality αT 1
      have h2 := comp_distTriang_mor_zero₃₁ _ (rot_of_distTriang _ hTT)
      have h3 : (toDerivedCategory' T).map (-coneProjection αT) ≫ (toDerivedCategory' T).map (shiftMap αT 1) = 0 := by
        apply (cancel_mono (toDerivedShiftIso LT 1).hom).mp
        rw [Category.assoc, hnat, Limits.zero_comp]
        have h4 : ((toDerivedCategory' T).map (-coneProjection αT) ≫ (toDerivedShiftIso KT 1).hom) ≫
            (-(((toDerivedCategory' T).map αT)⟦(1 : ℤ)⟧')) = 0 := by
          have := comp_distTriang_mor_zero₂₃ _ (rot_of_distTriang _ hTT)
          change ((quasiIsomorphisms' T).Q.mapTriangle.obj (mappingConeTriangle αT)).mor₃ ≫
            (-(((toDerivedCategory' T).map αT)⟦(1 : ℤ)⟧')) = 0 at this
          rw [hmor₃_T] at this; exact this
        rw [Preadditive.comp_neg, neg_eq_zero, Category.assoc] at h4
        exact h4
      rw [h3, Limits.zero_comp])
    (fun u hu ↦ Pretriangulated.Triangle.yoneda_exact₂ _ hTT u hu)
    (fun x hx ↦ by
      obtain ⟨y', hy'⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ hTT x hx
      rw [hmor₃_T, Category.assoc] at hy'
      exact ⟨(toDerivedShiftIso KT 1).hom ≫ y', hy'⟩)
    (fun y hy ↦ by
      obtain ⟨z', hz'⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ hTB y hy
      rw [hmor₃_B, Category.assoc] at hz'
      exact ⟨(toDerivedShiftIso KB 1).hom ≫ z', hz'⟩)
    (fun z hz ↦ by
      obtain ⟨w', hw'⟩ := Pretriangulated.Triangle.yoneda_exact₃ _ (rot_of_distTriang _ hTB)
        ((toDerivedShiftIso KB 1).inv ≫ z) (by
          change ((quasiIsomorphisms' B).Q.mapTriangle.obj (mappingConeTriangle αB)).mor₃ ≫
            (toDerivedShiftIso KB 1).inv ≫ z = 0
          rw [hmor₃_B, Category.assoc, Iso.hom_inv_id_assoc, hz])
      refine ⟨(toDerivedShiftIso LB 1).hom ≫ (-w'), ?_⟩
      have hw'' : (toDerivedShiftIso KB 1).inv ≫ z = ((toDerivedCategory' B).map αB)⟦(1 : ℤ)⟧' ≫ (-w') := by
        dsimp only [Triangle.rotate, Functor.mapTriangle_obj, mappingConeTriangle] at hw'
        simpa [Preadditive.neg_comp, Preadditive.comp_neg] using hw'
      rw [← Category.assoc, toDerivedShiftIso_naturality αB 1, Category.assoc, ← hw'', Iso.hom_inv_id_assoc])
    (restrictPrecomp_comp_strict ψ f₁ f₂ αB αT hsq)
    (restrictPrecomp_comp_strict ψ f₂ f₃ (coneInclusion αB) (coneInclusion αT)
      (DifferentialGradedModule.Hom.ext (LinearMap.ext fun l ↦
        Prod.ext rfl (by change f₁.toFun 0 = 0; exact map_zero f₁.toFun))))
    (restrictPrecomp_comp_strict ψ f₃ f₁1 (-coneProjection αB) (-coneProjection αT)
      (DifferentialGradedModule.Hom.ext (LinearMap.ext fun ⟨_, k⟩ ↦ by
        change f₁.toFun (-k) = -f₁.toFun k; exact map_neg f₁.toFun k)))
    (restrictPrecomp_comp_strict ψ f₁1 f₂1 (shiftMap αB 1) (shiftMap αT 1)
      (DifferentialGradedModule.Hom.ext (LinearMap.ext fun k ↦
        LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hsq) k)))
    (hf₁ N).1 (hf₂ N)
    (bijective_restrictPrecomp_shift1 ψ f₁ PK pK hpK_qi hPK hKT hf₁ N)
    (bijective_restrictPrecomp_shift1 ψ f₂ PL pL hpL_qi hPL hLT hf₂ N).2

/-- **Main homological-epimorphism theorem**: `sqzToFreeExt` is a homological epimorphism
whenever `φ` is, assuming `S` is homotopically projective over `R`. -/
theorem sqzToFreeExt_isHomologicalEpi (C : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} {β : Type}
    (BS : GradedVertexBasis S C.numVertices β)
    (hS_kproj : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (φ : C.toDGA.Hom S) (hφ_idem : ∀ v, φ.toAlgebraHom (C.idem v) = BS.idem v)
    (hφ : IsHomologicalEpi φ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C.toDGA C.idem ι)
    (wt : ι → ℕ) (hwt : ∀ j i, F_C.K.δ j i ≠ 0 → wt j < wt i)
    (hsq : ∀ i j (c : C.toDGA.A), C.idem (F_C.vR i) * c * C.idem (F_C.vL j) = 0)
    (d : SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)))
    (hd_fst : ∀ x, (d x).fst =
      C.toDGA.d x.fst + ∑ i, envAct C.toDGA (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
    (hd_sq : d.comp d = 0)
    (hd_mem : ∀ m x, x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      d x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) (m + 1))
    (hd_leib : ∀ m p x y,
      x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      y ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) p →
      d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y)) :
    IsHomologicalEpi (sqzToFreeExt F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let F_S := F_C.push φ hφ_idem
  let T := freeExtDGA BS F_S
  let ιS := freeExtIncl BS F_S
  let ψ : B.Hom T := sqzToFreeExt F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
  have hwt_S : ∀ j i, F_S.K.δ j i ≠ 0 → wt j < wt i := fun j i h ↦
    hwt j i fun h0 ↦ h (by change (envMap φ).toAlgebraHom (F_C.K.δ j i) = 0; rw [h0, map_zero])
  have hcomm : ∀ c : C.toDGA.A, ιS.toAlgebraHom (φ.toAlgebraHom c) = ψ.toAlgebraHom (incl.toAlgebraHom c) :=
    fun c ↦ (sqzToFreeExt_incl F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib c).symm
  have hgen : ∀ i : ι, ψ.toAlgebraHom ⟨0, TwistCol.gen F_C.K i⟩ = freeExtGen BS F_S i :=
    sqzToFreeExt_gen C.idem_deg0 F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
  let TB := restrictScalars ψ (regularModule T)
  let TS := restrictScalars ιS (regularModule T)
  let TC := restrictScalars incl TB
  have hTS_kproj : kProj S TS := leftOrthogonal_restrictScalars_freeExt BS hS_kproj F_S wt hwt_S
  have hTR_kproj : kProj (groundDGA R) (restrictScalars (baseHom T) (regularModule T)) :=
    kProj_ground_freeExt BS hS_kproj F_S wt hwt_S
  have hTCR_kproj : kProj (groundDGA R) (restrictScalars (baseHom C.toDGA) TC) := by
    let e : restrictScalars (baseHom C.toDGA) TC ≅ restrictScalars (baseHom T) (regularModule T) :=
      dgModIsoOfEquiv
        { toFun := LinearMap.id
          map_smul := fun (x : T.A) r ↦ by
            change x * ψ.toAlgebraHom (incl.toAlgebraHom (algebraMap R C.toDGA.A (show R from r))) =
              x * algebraMap R T.A (show R from r)
            rw [incl.toAlgebraHom.commutes, ψ.toAlgebraHom.commutes]
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl } LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact kProj_of_iso e.symm hTR_kproj
  have hTSR_kproj : kProj (groundDGA R) (restrictScalars (baseHom S) TS) := by
    let e : restrictScalars (baseHom S) TS ≅ restrictScalars (baseHom T) (regularModule T) :=
      dgModIsoOfEquiv
        { toFun := LinearMap.id
          map_smul := fun (x : T.A) r ↦ by
            change x * ιS.toAlgebraHom (algebraMap R S.A (show R from r)) =
              x * algebraMap R T.A (show R from r)
            rw [ιS.toAlgebraHom.commutes]
          map_grading := fun _ _ hx ↦ hx
          map_d := rfl } LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact kProj_of_iso e.symm hTR_kproj
  let KB := twistExtMod C.idem_deg0 C.idem_d C.idem_self F_C incl TC
  let KT := twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS
  let LB := indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TC
  let LT := indFreeMod BS F_S TS
  have hKB_kproj : kProj B KB := kProj_twistExtMod C.idem_deg0 C.idem_d C.idem_self F_C wt hwt incl TC hTCR_kproj
  have hKT_kproj : kProj T KT := kProj_twistExtMod BS.idem_mem BS.idem_d BS.idem_self F_S wt hwt_S ιS TS hTSR_kproj
  have hLT_kproj : kProj T LT := kProj_indFreeMod BS F_S hTS_kproj
  have hTC_smul : ∀ (m : TS.M) (c : C.toDGA.A), (op c • (show TC.M from m) : T.A) = op (φ.toAlgebraHom c) • m :=
    fun m c ↦ by
      change (show T.A from m) * ψ.toAlgebraHom (incl.toAlgebraHom c) =
        (show T.A from m) * ιS.toAlgebraHom (φ.toAlgebraHom c)
      rw [hcomm]
  let eTC : TC ≅ restrictScalars φ TS :=
    dgModIsoOfEquiv
      { toFun := LinearMap.id, map_smul := hTC_smul, map_grading := fun _ _ hx ↦ hx, map_d := rfl }
      LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hsand : ∀ (N : DifferentialGradedModule.{0, 0, 0} T) (k : ℤ) (θ : TS.M →ₗ[R] N.M) (u : (Env.E C.toDGA).A),
      sandMap (M := TS) (N := N) ιS k θ ((envMap φ).toAlgebraHom u) =
        sandMap (M := TC) (N := restrictScalars ψ N) incl k θ u := fun N k θ u ↦
    sandMap_envMap φ ιS incl ψ hcomm eTC k θ u
  let θ_KT : ι → TC.M →ₗ[R] KT.M :=
    teFamilyOfLin BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS (LinearMap.id : KT.M →ₗ[R] KT.M)
  have hθ_KT_p := teFamilyOfLin_props BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS
    (LinearMap.id : KT.M →ₗ[R] KT.M) 0 (fun n x hx ↦ KT.mem_grading_congr (by omega) hx) (fun _ _ ↦ rfl)
  let f₁ : KB ⟶ restrictScalars ψ KT :=
    teHomOfFamily C.idem_deg0 C.idem_d C.idem_self F_C incl TC (N := restrictScalars ψ KT) θ_KT
      (fun i p m hm ↦ KT.mem_grading_congr (by have : F_S.K.deg i = F_C.K.deg i := rfl; omega) (hθ_KT_p.1 i p m hm))
      (fun i m ↦ by change θ_KT i (op (C.idem (F_C.vL i)) • (show TC.M from m)) = _; rw [hTC_smul, hφ_idem]; exact hθ_KT_p.2.1 i m)
      (fun i m ↦ by
        change op (ψ.toAlgebraHom (incl.toAlgebraHom (C.idem (F_C.vR i)))) • θ_KT i m = _
        rw [← hcomm, hφ_idem]; exact hθ_KT_p.2.2 i m)
      (fun i ↦ by
        have hd := teFamilyOfHom_d BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS (𝟙 KT) i
        exact hd.trans (Finset.sum_congr rfl fun j _ ↦ hsand KT _ _ _))
  have hf₁_family : ∀ (N : DifferentialGradedModule.{0, 0, 0} T) (u : KT ⟶ N) (i : ι),
      teFamilyOfLin C.idem_deg0 C.idem_d C.idem_self F_C incl TC
        ((f₁ ≫ (restrictScalarsFunctor ψ).map u).toFun) i =
      teFamilyOfLin BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS u.toFun i := by
    intro N u i; ext (m : T.A)
    change u.toFun (f₁.toFun (teSingle C.idem_deg0 C.idem_d C.idem_self F_C incl TC i _ _)) = _
    dsimp only [f₁, teHomOfFamily]
    rw [teEval_single]
    change u.toFun (op (ψ.toAlgebraHom (incl.toAlgebraHom (C.idem (F_C.vR i)))) •
      θ_KT i (op (C.idem (F_C.vL i)) • (show TC.M from m))) = _
    rw [← hcomm, hφ_idem, hTC_smul, hφ_idem]
    exact congrArg u.toFun ((hθ_KT_p.2.2 i _).trans (hθ_KT_p.2.1 i m))
  have hf₁_bij : ∀ N : DifferentialGradedModule.{0, 0, 0} T,
      Function.Bijective (restrictPrecomp ψ f₁ (N := N)) := by
    intro N; constructor
    · intro u₁ u₂ hu
      obtain ⟨u₁, rfl⟩ := toDerived_surj_of_kProj hKT_kproj u₁
      obtain ⟨u₂, rfl⟩ := toDerived_surj_of_kProj hKT_kproj u₂
      rw [restrictPrecomp_map, restrictPrecomp_map] at hu
      obtain ⟨H⟩ := (toDerived_eq_iff_homotopic hKB_kproj _ _).mp hu
      letI : Module B.Aᵐᵒᵖ KB.M := KB.rmodule
      letI : Module B.Aᵐᵒᵖ ((restrictScalarsFunctor ψ).obj N).M := ((restrictScalarsFunctor ψ).obj N).rmodule
      have hH := teFamilyOfHomotopy C.idem_deg0 C.idem_d C.idem_self F_C incl TC H
      let HlinR : KB.M →ₗ[R] ((restrictScalarsFunctor ψ).obj N).M :=
        { toFun := fun x ↦ H.toLinearMap x, map_add' := H.toLinearMap.map_add
          map_smul' := fun r x ↦ by
            have := H.toLinearMap.map_smul (op (algebraMap R B.A r)) x
            simpa [op_algebraMap_smul] using this }
      let h : ι → TS.M →ₗ[R] N.M := fun i ↦
        (teFamilyOfLin C.idem_deg0 C.idem_d C.idem_self F_C incl TC HlinR i).comp (fdParity TC)
      have hhL : ∀ i (m : TS.M), h i (op (BS.idem (F_S.vL i)) • m) = h i m := fun i m ↦ by
        rw [show BS.idem (F_S.vL i) = φ.toAlgebraHom (C.idem (F_C.vL i)) from (hφ_idem _).symm, ← hTC_smul]
        exact hH.2.1 i m
      have hhR : ∀ i (m : TS.M), op (ιS.toAlgebraHom (BS.idem (F_S.vR i))) • h i m = h i m := fun i m ↦ by
        rw [show BS.idem (F_S.vR i) = φ.toAlgebraHom (C.idem (F_C.vR i)) from (hφ_idem _).symm, hcomm]
        exact hH.2.2.1 i m
      have hh_deg : ∀ i q (m : TS.M), m ∈ TS.grading q → h i m ∈ N.grading (q + (F_S.K.deg i - 1)) :=
        fun i q m hm ↦ N.mem_grading_congr (by have : F_S.K.deg i = F_C.K.deg i := rfl; omega) (hH.1 i q m hm)
      have haux := teHomOfFamily_aux BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS
        (fun i ↦ (h i).comp (fdParity TS)) (-1)
        (fun i q m hm ↦ N.mem_grading_congr (by omega) (hh_deg i q _ (fdParity_mem TS hm)))
        (fun i m ↦ by
          induction m using DirectSum.Decomposition.inductionOn TS.grading with
          | zero => simp [smul_zero]
          | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
          | @homogeneous q m =>
            have hm' : op (BS.idem (F_S.vL i)) • m.1 ∈ TS.grading q := by
              simpa using TS.smul_mem q 0 m.1 _ m.2 (BS.idem_mem _)
            change h i (fdParity TS (op (BS.idem (F_S.vL i)) • m.1)) = h i (fdParity TS m.1)
            rw [fdParity_of_mem TS m.2, fdParity_of_mem TS hm', map_zsmul, map_zsmul, hhL])
        (fun i m ↦ hhR i _)
      refine (toDerived_eq_iff_homotopic hKT_kproj u₁ u₂).mpr ⟨{
        toLinearMap :=
          { toFun := teEval BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS (fun i ↦ (h i).comp (fdParity TS))
            map_add' := map_add _
            map_smul' := fun a x ↦ teEval_smul _ _ _ _ _ _ _ x a.unop }
        map_grading := fun q x hx ↦ N.mem_grading_congr (by omega) (haux.1 q x hx)
        homotopy_eq := fun x ↦ by
          change u₁.toFun x - u₂.toFun x =
            N.d (teEval BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS (fun i ↦ (h i).comp (fdParity TS)) x) +
            teEval BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS (fun i ↦ (h i).comp (fdParity TS)) (KT.d x)
          rw [teEval_homotopy_eq BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS h hh_deg hhL hhR x]
          have heq : (fun i ↦ dRight TS N (h i) + ∑ j, sandMap ιS (F_S.K.deg j - 1) (h j) (F_S.K.δ j i)) =
              (fun i ↦ teFamilyOfLin BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS u₁.toFun i -
                teFamilyOfLin BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS u₂.toFun i) := by
            funext i
            rw [← hf₁_family N u₁ i, ← hf₁_family N u₂ i, hH.2.2.2 i]
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ hsand N _ _ _
          rw [heq]
          induction x using te_induction BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS with
          | h0 => simp
          | hadd _ _ h1 h2 => simp only [map_add] at *; rw [← h1, ← h2]; abel
          | hsingle i mv yv =>
            rw [teEval_single, LinearMap.sub_apply, smul_sub, ← teEval_single, ← teEval_single,
              teEval_teFamilyOfLin _ _ _ _ _ _ u₁.toFun u₁.map_smul,
              teEval_teFamilyOfLin _ _ _ _ _ _ u₂.toFun u₂.map_smul] }⟩
    · intro v
      obtain ⟨v₀, rfl⟩ := toDerived_surj_of_kProj hKB_kproj v
      let θ : ι → TS.M →ₗ[R] N.M := teFamilyOfLin C.idem_deg0 C.idem_d C.idem_self F_C incl TC v₀.toFun
      have hp := teFamilyOfLin_props C.idem_deg0 C.idem_d C.idem_self F_C incl TC v₀.toFun 0
        (fun n x hx ↦ (restrictScalars ψ N).mem_grading_congr (by omega) (v₀.map_grading n x hx)) v₀.map_smul
      let u : KT ⟶ N := teHomOfFamily BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS θ
        (fun i q m hm ↦ N.mem_grading_congr (by have : F_S.K.deg i = F_C.K.deg i := rfl; omega) (hp.1 i q m hm))
        (fun i m ↦ by
          rw [show BS.idem (F_S.vL i) = φ.toAlgebraHom (C.idem (F_C.vL i)) from (hφ_idem _).symm, ← hTC_smul]
          exact hp.2.1 i m)
        (fun i m ↦ by
          rw [show BS.idem (F_S.vR i) = φ.toAlgebraHom (C.idem (F_C.vR i)) from (hφ_idem _).symm, hcomm]
          exact hp.2.2 i m)
        (fun i ↦ by
          have hd := teFamilyOfHom_d C.idem_deg0 C.idem_d C.idem_self F_C incl TC v₀ i
          exact hd.trans (Finset.sum_congr rfl fun j _ ↦ (hsand N _ _ _).symm))
      refine ⟨(toDerivedCategory' T).map u, ?_⟩
      rw [restrictPrecomp_map]
      congr 1; apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
      let fu : KB ⟶ restrictScalars ψ N := f₁ ≫ (restrictScalarsFunctor ψ).map u
      have hlhs := teEval_teFamilyOfLin C.idem_deg0 C.idem_d C.idem_self F_C incl TC fu.toFun fu.map_smul x
      have hrhs := teEval_teFamilyOfLin C.idem_deg0 C.idem_d C.idem_self F_C incl TC v₀.toFun v₀.map_smul x
      change fu.toFun x = v₀.toFun x
      rw [← hlhs, ← hrhs]
      congr 1; congr 1; funext i
      rw [hf₁_family N u i]; ext m
      change teEval BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS θ (teSingle _ _ _ _ _ _ i _ _) = θ i m
      rw [teEval_single]
      dsimp only
      rw [show BS.idem (F_S.vR i) = φ.toAlgebraHom (C.idem (F_C.vR i)) from (hφ_idem _).symm,
        show BS.idem (F_S.vL i) = φ.toAlgebraHom (C.idem (F_C.vL i)) from (hφ_idem _).symm,
        hcomm, ← hTC_smul]
      exact (hp.2.2 i _).trans (hp.2.1 i m)
  let eRes {N : DifferentialGradedModule.{0, 0, 0} T} :
      restrictScalars φ (restrictScalars ιS N) ≅ restrictScalars incl (restrictScalars ψ N) :=
    dgModIsoOfEquiv
      { toFun := LinearMap.id
        map_smul := fun (x : N.M) c ↦ by
          change op (ιS.toAlgebraHom (φ.toAlgebraHom c)) • x = op (ψ.toAlgebraHom (incl.toAlgebraHom c)) • x
          rw [hcomm]
        map_grading := fun _ _ hx ↦ hx, map_d := rfl }
      LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
  let u₂ : TC ⟶ restrictScalars incl (restrictScalars ψ LT) :=
    eTC.hom ≫ (restrictScalarsFunctor φ).map (indFreeUnit BS F_S TS) ≫ eRes.hom
  let f₂ : LB ⟶ restrictScalars ψ LT :=
    indSqzLift C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib u₂
  obtain ⟨P, p, hp_qi_raw, hP⟩ := exists_quasiIso_leftOrthogonal_acyclic C.toDGA TC
  have hp_qi : IsIso ((toDerivedCategory' C.toDGA).map p) :=
    (isIso_q_map_toHomotopyCategory_map_iff C.toDGA p).mpr hp_qi_raw
  let pL : indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P ⟶ LB :=
    indSqzMap C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib p
  have hpL_qi : IsIso ((toDerivedCategory' B).map pL) :=
    indSqzMap_isIso_Q_of_fd C F_C wt hwt hsq d hd_fst hd_snd hd_sq hd_mem hd_leib p hp_qi
  have hPL : kProj B (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P) :=
    kProj_indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib hP
  obtain ⟨hφ_full, hφ_faith⟩ := (isHomologicalEpi_iff_fullyFaithful φ).mp hφ
  have hφ_bij : ∀ (NS : DifferentialGradedModule.{0, 0, 0} S),
      Function.Bijective (restrictPrecomp φ (p ≫ eTC.hom) (N := NS)) := by
    intro NS
    have hff : Function.Bijective ((derivedRestriction φ).map :
        ((toDerivedCategory' S).obj TS ⟶ (toDerivedCategory' S).obj NS) → _) :=
      ⟨fun _ _ h ↦ hφ_faith.map_injective h, (derivedRestriction φ).map_surjective⟩
    have heq : restrictPrecomp φ (p ≫ eTC.hom) (N := NS) =
        fun u ↦ (toDerivedCategory' C.toDGA).map (p ≫ eTC.hom) ≫ (derivedRestrictionObjIso φ TS).inv ≫
          (derivedRestriction φ).map u ≫ (derivedRestrictionObjIso φ NS).hom := rfl
    rw [heq]
    haveI : IsIso ((toDerivedCategory' C.toDGA).map (p ≫ eTC.hom)) := by
      rw [Functor.map_comp]; infer_instance
    refine ⟨fun u₁ u₂ h ↦ hff.1 ?_, fun v ↦ ?_⟩
    · exact (cancel_mono (derivedRestrictionObjIso φ NS).hom).mp
        ((cancel_epi (derivedRestrictionObjIso φ TS).inv).mp
          ((cancel_epi ((toDerivedCategory' C.toDGA).map (p ≫ eTC.hom))).mp h))
    · obtain ⟨u, hu⟩ := hff.2 ((derivedRestrictionObjIso φ TS).hom ≫
        inv ((toDerivedCategory' C.toDGA).map (p ≫ eTC.hom)) ≫ v ≫ (derivedRestrictionObjIso φ NS).inv)
      exact ⟨u, by dsimp only; rw [hu]; simp⟩
  have hf₂_bij : ∀ N : DifferentialGradedModule.{0, 0, 0} T,
      Function.Bijective (restrictPrecomp ψ f₂ (N := N)) := by
    intro N; constructor
    · intro u₁ u₂ hu
      obtain ⟨u₁, rfl⟩ := toDerived_surj_of_kProj hLT_kproj u₁
      obtain ⟨u₂, rfl⟩ := toDerived_surj_of_kProj hLT_kproj u₂
      rw [restrictPrecomp_map, restrictPrecomp_map] at hu
      have hp : (toDerivedCategory' B).map (pL ≫ f₂ ≫ (restrictScalarsFunctor ψ).map u₁) =
          (toDerivedCategory' B).map (pL ≫ f₂ ≫ (restrictScalarsFunctor ψ).map u₂) := by
        simp only [Functor.map_comp, hu]
      obtain ⟨HB⟩ := (toDerived_eq_iff_homotopic hPL _ _).mp hp
      let g₁ := indFreeUnit BS F_S TS ≫ (restrictScalarsFunctor ιS).map u₁
      let g₂ := indFreeUnit BS F_S TS ≫ (restrictScalarsFunctor ιS).map u₂
      have hcomm_u : ∀ (u : LT ⟶ N),
          indSqzUnit C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P ≫
            (restrictScalarsFunctor incl).map (pL ≫ f₂ ≫ (restrictScalarsFunctor ψ).map u) =
          (p ≫ eTC.hom) ≫ (restrictScalarsFunctor φ).map (indFreeUnit BS F_S TS ≫ (restrictScalarsFunctor ιS).map u) ≫
            eRes.hom := fun u ↦ DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
        change u.toFun (f₂.toFun (pL.toFun (x, 0))) = u.toFun (show LT.M from (show TS.M from p.toFun x, 0))
        rw [show pL.toFun (x, 0) = (p.toFun x, 0) from
            indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib _ x,
          show f₂.toFun (p.toFun x, 0) = (show LT.M from (show TS.M from p.toFun x, 0)) from
            indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib _ (p.toFun x)])
      letI : Module B.Aᵐᵒᵖ (restrictScalars ψ N).M := (restrictScalars ψ N).rmodule
      letI : Module B.Aᵐᵒᵖ ((restrictScalarsFunctor ψ).obj N).M := ((restrictScalarsFunctor ψ).obj N).rmodule
      let IP' := indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P
      letI : Module B.Aᵐᵒᵖ IP'.M := IP'.rmodule
      let HC : Homotopy ((p ≫ eTC.hom) ≫ (restrictScalarsFunctor φ).map g₁ ≫ eRes.hom)
          ((p ≫ eTC.hom) ≫ (restrictScalarsFunctor φ).map g₂ ≫ eRes.hom) :=
        { toLinearMap :=
            { toFun := fun x ↦ HB.toLinearMap (x, 0)
              map_add' := fun x₁ x₂ ↦
                (congrArg HB.toLinearMap (Prod.ext rfl (add_zero _).symm)).trans
                  (HB.toLinearMap.map_add (show IP'.M from (x₁, 0)) (show IP'.M from (x₂, 0)))
              map_smul' := fun c x ↦ by
                have hu := (indSqzUnit C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P).map_smul x c.unop
                exact (congrArg HB.toLinearMap hu).trans (HB.toLinearMap.map_smul (op (incl.toAlgebraHom c.unop)) (x, 0)) }
          map_grading := fun q x hx ↦ HB.map_grading q (x, 0) ⟨hx, Submodule.zero_mem _⟩
          homotopy_eq := fun x ↦ by
            have he := HB.homotopy_eq (x, 0)
            have h1 := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (hcomm_u u₁)) x
            have h2 := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun (hcomm_u u₂)) x
            have hd : (show IP'.M from (P.d x, 0)) = IP'.d (x, 0) :=
              LinearMap.congr_fun (indSqzUnit C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P).map_d x
            change (show N.M from _) - (show N.M from _) =
              N.d (show N.M from HB.toLinearMap (x, 0)) + (show N.M from HB.toLinearMap (show IP'.M from (P.d x, 0)))
            rw [hd]
            exact (congrArg₂ (· - ·) h1.symm h2.symm).trans he }
      have hqC := (toDerived_eq_iff_homotopic hP _ _).mpr ⟨HC⟩
      simp only [Functor.map_comp, ← Category.assoc] at hqC
      have hqC' := (cancel_mono ((toDerivedCategory' C.toDGA).map eRes.hom)).mp hqC
      rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
        ← restrictPrecomp_map φ (p ≫ eTC.hom) g₁, ← restrictPrecomp_map φ (p ≫ eTC.hom) g₂] at hqC'
      obtain ⟨HS⟩ := (toDerived_eq_iff_homotopic hTS_kproj g₁ g₂).mp ((hφ_bij (restrictScalars ιS N)).1 hqC')
      exact (toDerived_eq_iff_homotopic hLT_kproj u₁ u₂).mpr ⟨indFreeLiftHomotopy BS F_S HS⟩
    · intro v
      obtain ⟨v₀, hv₀⟩ := toDerived_surj_of_kProj hPL ((toDerivedCategory' B).map pL ≫ v)
      let wC : P ⟶ restrictScalars φ (restrictScalars ιS N) :=
        indSqzUnit C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P ≫
          (restrictScalarsFunctor incl).map v₀ ≫ eRes.inv
      obtain ⟨g, hg⟩ := (hφ_bij (restrictScalars ιS N)).2 ((toDerivedCategory' C.toDGA).map wC)
      obtain ⟨g₀, rfl⟩ := toDerived_surj_of_kProj hTS_kproj g
      rw [restrictPrecomp_map] at hg
      obtain ⟨HC⟩ := (toDerived_eq_iff_homotopic hP _ _).mp hg
      let u₀ : LT ⟶ N := indFreeLift BS F_S g₀
      have hcomm_u :
          indSqzUnit C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib P ≫
            (restrictScalarsFunctor incl).map (pL ≫ f₂ ≫ (restrictScalarsFunctor ψ).map u₀) =
          (p ≫ eTC.hom) ≫ (restrictScalarsFunctor φ).map g₀ ≫ eRes.hom :=
        DifferentialGradedModule.Hom.ext (LinearMap.ext fun x ↦ by
          change u₀.toFun (f₂.toFun (pL.toFun (x, 0))) = g₀.toFun (p.toFun x)
          rw [show pL.toFun (x, 0) = (p.toFun x, 0) from
              indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib _ x,
            show f₂.toFun (p.toFun x, 0) = (show LT.M from (show TS.M from p.toFun x, 0)) from
              indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib _ (p.toFun x),
            show u₀.toFun (show LT.M from (show TS.M from p.toFun x, 0)) = g₀.toFun (p.toFun x) from
              indFreeLiftLin_zero BS F_S g₀.toFun _])
      let HB : Homotopy (pL ≫ f₂ ≫ (restrictScalarsFunctor ψ).map u₀) v₀ :=
        indSqzLiftHomotopy C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
          { toLinearMap :=
              { toFun := fun x ↦ HC.toLinearMap x
                map_add' := HC.toLinearMap.map_add
                map_smul' := fun c x ↦ by
                  change HC.toLinearMap (c • x) = op (ψ.toAlgebraHom (incl.toAlgebraHom c.unop)) • (show N.M from HC.toLinearMap x)
                  have := HC.toLinearMap.map_smul c x
                  change HC.toLinearMap (c • x) = op (ιS.toAlgebraHom (φ.toAlgebraHom c.unop)) • (show N.M from HC.toLinearMap x) at this
                  rw [this, hcomm] }
            map_grading := HC.map_grading
            homotopy_eq := fun x ↦ by
              have h1 := LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hcomm_u) x
              exact (congrArg (· - _) h1).trans (HC.homotopy_eq x) }
      refine ⟨(toDerivedCategory' T).map u₀, ?_⟩
      rw [restrictPrecomp_map]
      refine (cancel_epi ((toDerivedCategory' B).map pL)).mp ?_
      rw [← Functor.map_comp, ← hv₀]
      exact (toDerived_eq_iff_homotopic hPL _ _).mpr ⟨HB⟩
  have hsq_α : indSqzAlpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB ≫ f₂ =
      f₁ ≫ (restrictScalarsFunctor ψ).map (indFreeAlpha BS F_S (regularModule T)) := by
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro k
    induction k using te_induction C.idem_deg0 C.idem_d C.idem_self F_C incl TC with
    | h0 => simp
    | hadd x₁ x₂ h1 h2 =>
      change f₂.toFun ((indSqzAlpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB).toFun (x₁ + x₂)) =
        (indFreeAlpha BS F_S (regularModule T)).toFun (f₁.toFun (x₁ + x₂))
      rw [map_add, map_add, map_add, map_add]
      exact congrArg₂ (· + ·) h1 h2
    | hsingle i mv yv =>
      change f₂.toFun ((indSqzAlpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB).toFun
          (teSingle C.idem_deg0 C.idem_d C.idem_self F_C incl TC i mv yv)) =
        (indFreeAlpha BS F_S (regularModule T)).toFun
          (teEval C.idem_deg0 C.idem_d C.idem_self F_C incl TC (N := restrictScalars ψ KT) θ_KT
            (teSingle C.idem_deg0 C.idem_d C.idem_self F_C incl TC i mv yv))
      dsimp only [indSqzAlpha, teHomOfFamily]
      rw [teEval_single, f₂.map_smul, teEval_single]
      letI : Module B.Aᵐᵒᵖ LB.M := LB.rmodule
      letI : Module B.Aᵐᵒᵖ TB.M := TB.rmodule
      letI : Module T.Aᵐᵒᵖ LT.M := LT.rmodule
      have hαs := (indFreeAlpha BS F_S (regularModule T)).map_smul (θ_KT i mv.1) (ψ.toAlgebraHom yv.1)
      change op (ψ.toAlgebraHom yv.1) • (show LT.M from f₂.toFun
          ((show LB.M from (show TB.M from op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • (show TB.M from mv.1), 0)) -
          op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • (show LB.M from (mv.1, 0)))) =
        (indFreeAlpha BS F_S (regularModule T)).toFun (op (ψ.toAlgebraHom yv.1) • θ_KT i mv.1)
      rw [hαs, map_sub f₂.toFun]
      let mT : T.A := mv.1
      let gT : T.A := freeExtGen BS F_S i
      rw [f₂.map_smul,
        show f₂.toFun (show LB.M from (show TB.M from op (⟨0, TwistCol.gen F_C.K i⟩ : B.A) • (show TB.M from mT), 0)) =
          (show LT.M from (show TS.M from mT * gT, 0)) from
          (indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib u₂.toFun _).trans
            (by change (mT * ψ.toAlgebraHom ⟨0, TwistCol.gen F_C.K i⟩, 0) = _; rw [hgen]),
        show f₂.toFun (show LB.M from (mv.1, 0)) = (show LT.M from (show TS.M from mT, 0)) from
          indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib u₂.toFun _]
      congr 1
      change (show LT.M from (show TS.M from mT * gT, 0)) -
          op (ψ.toAlgebraHom ⟨0, TwistCol.gen F_C.K i⟩) • (show LT.M from (show TS.M from mT, 0)) =
        teEval BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS _
          (teSingle BS.idem_mem BS.idem_d BS.idem_self F_S ιS TS i _ _)
      rw [hgen i]
      rw [teEval_single]
      change (show LT.M from (show TS.M from mT * gT, 0)) - op gT • (show LT.M from (show TS.M from mT, 0)) =
        op (ιS.toAlgebraHom (BS.idem (F_S.vR i))) •
          ((show LT.M from (show TS.M from (show T.A from op (BS.idem (F_S.vL i)) • (show TS.M from mT)) * gT, 0)) -
          op gT • (show LT.M from (op (BS.idem (F_S.vL i)) • (show TS.M from mT), 0)))
      rw [smul_sub,
        show op (BS.idem (F_S.vL i)) • (show TS.M from mT) = mT from by
          rw [show BS.idem (F_S.vL i) = φ.toAlgebraHom (C.idem (F_C.vL i)) from (hφ_idem _).symm, ← hTC_smul]; exact mv.2]
      have hgm : op gT • (show LT.M from (show TS.M from mT, 0)) =
          op (ιS.toAlgebraHom (BS.idem (F_S.vR i))) • op gT • (show LT.M from (show TS.M from mT, 0)) := by
        rw [← mul_smul, ← op_mul, show ιS.toAlgebraHom (BS.idem (F_S.vR i)) = _ from rfl]
        exact congrArg (fun a : T.A ↦ op a • (show LT.M from (show TS.M from mT, 0))) (freeExtGen_right BS F_S i).symm
      have hrm : (show LT.M from (show TS.M from mT * gT, 0)) =
          op (ιS.toAlgebraHom (BS.idem (F_S.vR i))) • (show LT.M from (show TS.M from mT * gT, 0)) := by
        change (show TS.M from mT * gT, 0) =
          (indFreeAct BS F_S TS (freeExtOfS BS F_S (BS.idem (F_S.vR i))) (show TS.M from mT * gT)) + (0, op _ • 0)
        rw [indFreeAct_ofS, smul_zero]
        exact Prod.ext (by
          change mT * gT = mT * gT * ιS.toAlgebraHom (BS.idem (F_S.vR i)) + 0
          rw [add_zero, mul_assoc, freeExtGen_right]) (add_zero _).symm
      exact congrArg₂ (· - ·) hrm hgm
  have hf₃_bij := bijective_restrictPrecomp_cone ψ
    (indSqzAlpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB)
    (indFreeAlpha BS F_S (regularModule T)) f₁ f₂ hsq_α
    KB (𝟙 KB) (by rw [CategoryTheory.Functor.map_id]; infer_instance) hKB_kproj
    _ pL hpL_qi hPL hKT_kproj hLT_kproj hf₁_bij hf₂_bij
  refine isHomologicalEpi_of_regular ψ (isIso_counit_app_of_bijective _ _ fun Y ↦ ?_)
  obtain ⟨N, ⟨eN⟩⟩ := exists_toDerivedCategory_iso Y
  refine bijective_map_of_iso _ eN ?_
  let qB := coneToQuotHom
    (indSqzAlpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB)
    (indSqzAug C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB)
    (indSqzAug_comp_alpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB)
  let qT := coneToQuotHom
    (indFreeAlpha BS F_S (regularModule T))
    (indFreeAug BS F_S (regularModule T))
    (indFreeAug_comp_alpha BS F_S (regularModule T))
  haveI : IsIso ((toDerivedCategory' B).map qB) :=
    indSqz_coneToQuot_isIso C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB
  haveI : IsIso ((toDerivedCategory' T).map qT) :=
    indFree_coneToQuot_isIso BS F_S (regularModule T)
  let f₃ : coneModule (indSqzAlpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB) ⟶
      restrictScalars ψ (coneModule (indFreeAlpha BS F_S (regularModule T))) :=
    { toFun := f₂.toFun.prodMap f₁.toFun
      map_smul := fun ⟨l, k⟩ b ↦ Prod.ext (f₂.map_smul l b) (f₁.map_smul k b)
      map_grading := fun p ⟨l, k⟩ hlk ↦
        (coneGrading_mem p _).mpr ⟨f₂.map_grading p l ((coneGrading_mem p _).mp hlk).1,
          f₁.map_grading (p + 1) k ((coneGrading_mem p _).mp hlk).2⟩
      map_d := LinearMap.ext fun ⟨l, k⟩ ↦ Prod.ext
        (by
          change (show LT.M from f₂.toFun (LB.d l + _)) =
            LT.d (show LT.M from f₂.toFun l) + (indFreeAlpha BS F_S (regularModule T)).toFun (show KT.M from f₁.toFun k)
          rw [show (show LT.M from f₂.toFun (LB.d l + _)) = f₂.toFun (LB.d l) + f₂.toFun _ from map_add f₂.toFun _ _]
          exact congrArg₂ (· + ·) (LinearMap.congr_fun f₂.map_d l)
            (LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun hsq_α) k))
        (by
          exact (map_neg f₁.toFun (KB.d k)).trans (congrArg Neg.neg (LinearMap.congr_fun f₁.map_d k))) }
  have hf₃_q : qB ≫ 𝟙 TB = f₃ ≫ (restrictScalarsFunctor ψ).map qT := by
    rw [Category.comp_id]
    have haug : indSqzAug C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib TB =
        f₂ ≫ (restrictScalarsFunctor ψ).map (indFreeAug BS F_S (regularModule T)) := by
      rw [← indSqzLift_unique C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
        (f₂ ≫ (restrictScalarsFunctor ψ).map (indFreeAug BS F_S (regularModule T)))]
      dsimp only [indSqzAug]
      congr 1; apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro x
      change (show T.A from x) = (indFreeAug BS F_S (regularModule T)).toFun (f₂.toFun (x, 0))
      rw [show f₂.toFun (x, 0) = (show LT.M from (show TS.M from x, 0)) from
          indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib u₂.toFun x,
        show (indFreeAug BS F_S (regularModule T)).toFun (show LT.M from (show TS.M from x, 0)) = (show T.A from x) from
          indFreeLiftLin_zero BS F_S (X := TS) (N := regularModule T)
            (DifferentialGradedModule.Hom.toFun (𝟙 TS)) (show TS.M from x)]
    apply DifferentialGradedModule.Hom.ext; apply LinearMap.ext; intro ⟨l, k⟩
    exact LinearMap.congr_fun (congrArg DifferentialGradedModule.Hom.toFun haug) l
  have hcomp : ∀ u : (toDerivedCategory' T).obj (regularModule T) ⟶ (toDerivedCategory' T).obj N,
      (toDerivedCategory' B).map qB ≫ (derivedRestrictionObjIso ψ (regularModule T)).inv ≫
        (derivedRestriction ψ).map u ≫ (derivedRestrictionObjIso ψ N).hom =
      restrictPrecomp ψ _ ((toDerivedCategory' T).map qT ≫ u) := fun u ↦ by
    have h := restrictPrecomp_comp_strict ψ _ (𝟙 TB) qB qT hf₃_q u
    simpa [restrictPrecomp] using h.symm
  have h3 := hf₃_bij N
  refine ⟨fun u₁ u₂ hu ↦ ?_, fun v ↦ ?_⟩
  · apply (cancel_epi ((toDerivedCategory' T).map qT)).mp
    exact h3.1 (by rw [← hcomp u₁, ← hcomp u₂, hu])
  · obtain ⟨w, hw⟩ := h3.2 ((toDerivedCategory' B).map qB ≫ (derivedRestrictionObjIso ψ (regularModule T)).inv ≫
      v ≫ (derivedRestrictionObjIso ψ N).hom)
    refine ⟨inv ((toDerivedCategory' T).map qT) ≫ w, ?_⟩
    have hc := hcomp (inv ((toDerivedCategory' T).map qT) ≫ w)
    rw [IsIso.hom_inv_id_assoc, hw] at hc
    exact (cancel_mono (derivedRestrictionObjIso ψ N).hom).mp
      ((cancel_epi (derivedRestrictionObjIso ψ (regularModule T)).inv).mp
        ((cancel_epi ((toDerivedCategory' B).map qB)).mp hc))

end HomologicalEpi

/-! ## Section 5: Compact localization preservation for `sqzToFreeExt` -/

section CompactLoc

variable {R : Type} [CommRing R]

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

/-- Restrict a strict morphism to an idempotent corner `M · e`. -/
private def idemCornerMap {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (u : M ⟶ N)
    (e : A.A) (he_m : e ∈ A.grading 0) (he_d : A.d e = 0) :
    idemCorner M e he_m he_d ⟶ idemCorner N e he_m he_d where
  toFun :=
    { toFun := fun x ↦ ⟨u.toFun x.1, by change op e • u.toFun x.1 = _; rw [← u.map_smul, x.2]⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add u.toFun _ _)
      map_smul' := fun r _ ↦ Subtype.ext (map_smul u.toFun r _) }
  map_smul x r := Subtype.ext (by
    change u.toFun ((show R from r) • x.1) = (show R from r) • u.toFun x.1; exact map_smul u.toFun _ _)
  map_grading p x hx := u.map_grading p x.1 hx
  map_d := LinearMap.ext fun x ↦ Subtype.ext (LinearMap.congr_fun u.map_d x.1)

private lemma isIso_Q_idemCornerMap {A : DifferentialGradedAlgebra.{0, 0} R}
    {M N : DifferentialGradedModule.{0, 0, 0} A} (u : M ⟶ N)
    (hu : IsIso ((quasiIsomorphisms' A).Q.map ((toHomotopyCategory A).map u)))
    (e : A.A) (he_m : e ∈ A.grading 0) (he_d : A.d e = 0) (he_i : e * e = e) :
    IsIso ((quasiIsomorphisms' (groundDGA R)).Q.map
      ((toHomotopyCategory (groundDGA R)).map (idemCornerMap u e he_m he_d))) := by
  have huR := isIso_Q_restrictScalars (baseHom A) u hu
  rw [isIso_Q_map_iff_isZero_cone, isZero_dQ_iff] at huR ⊢
  let f := idemCornerMap u e he_m he_d
  let uR := (restrictScalarsFunctor (baseHom A)).map u
  let i : coneModule f ⟶ coneModule uR :=
    { toFun :=
        { toFun := fun ⟨y, x⟩ ↦ (y.1, x.1)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun ⟨y, x⟩ r ↦ Prod.ext
        (by change (show R from r) • y.1 = op (algebraMap R A.A (show R from r)) • y.1; rw [op_algebraMap_smul])
        (by change (show R from r) • x.1 = op (algebraMap R A.A (show R from r)) • x.1; rw [op_algebraMap_smul])
      map_grading := fun _ _ h ↦ h
      map_d := rfl }
  let r : coneModule uR ⟶ coneModule f :=
    { toFun :=
        { toFun := fun ⟨(y : N.M), (x : M.M)⟩ ↦
            (⟨op e • y, by change op e • op e • y = _; rw [← mul_smul, ← op_mul, he_i]⟩,
             ⟨op e • x, by change op e • op e • x = _; rw [← mul_smul, ← op_mul, he_i]⟩)
          map_add' := fun ⟨(y₁ : N.M), (x₁ : M.M)⟩ ⟨(y₂ : N.M), (x₂ : M.M)⟩ ↦
            Prod.ext (Subtype.ext (smul_add (op e) y₁ y₂)) (Subtype.ext (smul_add (op e) x₁ x₂))
          map_smul' := fun c ⟨(y : N.M), (x : M.M)⟩ ↦
            Prod.ext (Subtype.ext (smul_comm (op e) c y)) (Subtype.ext (smul_comm (op e) c x)) }
      map_smul := fun ⟨(y : N.M), (x : M.M)⟩ c ↦ Prod.ext
        (Subtype.ext (by change op e • op (algebraMap R A.A (show R from c)) • y = (show R from c) • op e • y
                         rw [op_algebraMap_smul, smul_comm]))
        (Subtype.ext (by change op e • op (algebraMap R A.A (show R from c)) • x = (show R from c) • op e • x
                         rw [op_algebraMap_smul, smul_comm]))
      map_grading := fun p ⟨(y : N.M), (x : M.M)⟩ hxy ↦
        ⟨N.mem_grading_congr (by omega) (N.smul_mem p 0 y e ((coneGrading_mem p _).mp hxy).1 he_m),
         M.mem_grading_congr (by omega) (M.smul_mem (p + 1) 0 x e ((coneGrading_mem p _).mp hxy).2 he_m)⟩
      map_d := LinearMap.ext fun ⟨(y : N.M), (x : M.M)⟩ ↦ Prod.ext
        (Subtype.ext (by
          change op e • (N.d y + u.toFun x) = N.d (op e • y) + u.toFun (op e • x)
          rw [smul_add, d_op_idem_smul N he_m he_d y, u.map_smul]))
        (Subtype.ext (by
          change op e • (-M.d x) = -M.d (op e • x)
          rw [smul_neg, d_op_idem_smul M he_m he_d x])) }
  have huR' : ∀ n (x : (coneModule uR).M), x ∈ (coneModule uR).grading (n + 1) →
      (coneModule uR).d x = 0 → ∃ y ∈ (coneModule uR).grading n, (coneModule uR).d y = x :=
    exists_d_eq_of_acyclic huR
  exact (FiniteDirectedDGA.acyclic_iff_exists_d_eq _).mpr (acyclic_of_retract i r
    (fun ⟨y, x⟩ ↦ Prod.ext (Subtype.ext y.2) (Subtype.ext x.2)) huR')

set_option maxHeartbeats 800000 in
/-- **Essential-image lifting**: any object `Y` of `D(twistedSqzDGA F_C …)` whose restriction to
`C.toDGA` lies in the essential image of `derivedRestriction φ` lifts along
`derivedRestriction (sqzToFreeExt …)`, assuming `S` is homotopically projective over `R`. -/
theorem exists_derivedRestriction_sqzToFreeExt_iso_of_restrict (C : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} {β : Type}
    (BS : GradedVertexBasis S C.numVertices β)
    (hS_kproj : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (φ : C.toDGA.Hom S) (hφ_idem : ∀ v, φ.toAlgebraHom (C.idem v) = BS.idem v)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C.toDGA C.idem ι)
    (wt : ι → ℕ) (hwt : ∀ j i, F_C.K.δ j i ≠ 0 → wt j < wt i)
    (hsq : ∀ i j (c : C.toDGA.A), C.idem (F_C.vR i) * c * C.idem (F_C.vL j) = 0)
    (d : SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)))
    (hd_fst : ∀ x, (d x).fst =
      C.toDGA.d x.fst + ∑ i, envAct C.toDGA (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
    (hd_sq : d.comp d = 0)
    (hd_mem : ∀ m x, x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      d x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) (m + 1))
    (hd_leib : ∀ m p x y,
      x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      y ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) p →
      d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y))
    (Y : derivedCategory' (twistedSqzDGA F_C d hd_sq hd_mem hd_leib))
    (hY : ∃ Z₀, Nonempty ((derivedRestriction φ).obj Z₀ ≅
      (derivedRestriction (twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib)).obj Y)) :
    ∃ Z, Nonempty ((derivedRestriction
      (sqzToFreeExt F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib)).obj Z ≅ Y) := by
  classical
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let F_S := F_C.push φ hφ_idem
  let T := freeExtDGA BS F_S
  let ιS := freeExtIncl BS F_S
  let ψ : B.Hom T := sqzToFreeExt F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
  have hcomm : ψ.comp incl = ιS.comp φ := dgaHom_ext fun c ↦
    sqzToFreeExt_incl F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib c
  have hgen : ∀ i : ι, ψ.toAlgebraHom ⟨0, TwistCol.gen F_C.K i⟩ = freeExtGen BS F_S i :=
    sqzToFreeExt_gen C.idem_deg0 F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
  obtain ⟨Q₀, ⟨eQ₀⟩⟩ := exists_toDerivedCategory_iso Y
  obtain ⟨Q, q, hq_qi, hQ⟩ := exists_quasiIso_leftOrthogonal_acyclic B Q₀
  haveI : IsIso ((toDerivedCategory' B).map q) :=
    (isIso_q_map_toHomotopyCategory_map_iff B q).mpr hq_qi
  let eQ : (toDerivedCategory' B).obj Q ≅ Y := asIso ((toDerivedCategory' B).map q) ≪≫ eQ₀
  let QC := restrictScalars incl Q
  have hQC : kProj C.toDGA QC :=
    kProj_restrict incl (kProj_twistedSqz_over_C C F_C wt hwt d hd_fst hd_snd hd_sq hd_mem hd_leib) hQ
  have hQCR : kProj (groundDGA R) (restrictScalars (baseHom C.toDGA) QC) :=
    kProj_restrict (baseHom C.toDGA) (kProj_ground_of_fd C) hQC
  obtain ⟨Z₀, ⟨eZ₀_Y⟩⟩ := hY
  let eZ₀ : (derivedRestriction φ).obj Z₀ ≅ (toDerivedCategory' C.toDGA).obj QC :=
    eZ₀_Y ≪≫ (derivedRestriction incl).mapIso eQ.symm ≪≫ derivedRestrictionObjIso incl Q
  obtain ⟨Y₀, ⟨eY₀⟩⟩ := exists_toDerivedCategory_iso Z₀
  obtain ⟨Yt, py, hpy_qi, hYt⟩ := exists_quasiIso_leftOrthogonal_acyclic S Y₀
  haveI : IsIso ((toDerivedCategory' S).map py) :=
    (isIso_q_map_toHomotopyCategory_map_iff S py).mpr hpy_qi
  let YtC := restrictScalars φ Yt
  let eQY : (toDerivedCategory' C.toDGA).obj QC ≅ (toDerivedCategory' C.toDGA).obj YtC :=
    eZ₀.symm ≪≫ (derivedRestriction φ).mapIso (eY₀.symm ≪≫ (asIso ((toDerivedCategory' S).map py)).symm) ≪≫
      derivedRestrictionObjIso φ Yt
  obtain ⟨u, hu_eq⟩ := toDerived_surj_of_kProj hQC eQY.hom
  haveI hu_qi : IsIso ((toDerivedCategory' C.toDGA).map u) := by rw [hu_eq]; infer_instance
  have hYtR : kProj (groundDGA R) (restrictScalars (baseHom S) Yt) :=
    kProj_restrict (baseHom S) hS_kproj hYt
  have hYtCR : kProj (groundDGA R) (restrictScalars (baseHom C.toDGA) YtC) := by
    let e : restrictScalars (baseHom C.toDGA) YtC ≅ restrictScalars (baseHom S) Yt :=
      dgModIsoOfEquiv
        { toFun := LinearMap.id
          map_smul := fun (y : Yt.M) r ↦ by
            change op (φ.toAlgebraHom (algebraMap R C.toDGA.A (show R from r))) • y =
              op (algebraMap R S.A (show R from r)) • y
            rw [φ.toAlgebraHom.commutes]
          map_grading := fun _ _ hy ↦ hy, map_d := rfl }
        LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
    exact kProj_of_iso e.symm hYtR
  have hinv : ∀ v : Fin C.numVertices,
      ∃ vc : idemCorner YtC (C.idem v) (C.idem_deg0 v) (C.idem_d v) ⟶
        idemCorner QC (C.idem v) (C.idem_deg0 v) (C.idem_d v),
        Homotopic (idemCornerMap u (C.idem v) (C.idem_deg0 v) (C.idem_d v) ≫ vc)
          (𝟙 (idemCorner QC (C.idem v) (C.idem_deg0 v) (C.idem_d v))) ∧
        Homotopic (vc ≫ idemCornerMap u (C.idem v) (C.idem_deg0 v) (C.idem_d v))
          (𝟙 (idemCorner YtC (C.idem v) (C.idem_deg0 v) (C.idem_d v))) := fun v ↦
    exists_homotopyInverse_of_kProj
      (kProj_idemCorner QC (C.idem v) (C.idem_deg0 v) (C.idem_d v) (C.idem_self v) hQCR)
      (kProj_idemCorner YtC (C.idem v) (C.idem_deg0 v) (C.idem_d v) (C.idem_self v) hYtCR)
      (idemCornerMap u (C.idem v) (C.idem_deg0 v) (C.idem_d v))
      (isIso_Q_idemCornerMap u hu_qi (C.idem v) (C.idem_deg0 v) (C.idem_d v) (C.idem_self v))
  letI : Module B.Aᵐᵒᵖ Q.M := Q.rmodule
  letI : IsScalarTower R B.Aᵐᵒᵖ Q.M := Q.isScalarTower
  let gQ (i : ι) : B.A := ⟨0, TwistCol.gen F_C.K i⟩
  have hgQ_m : ∀ i, gQ i ∈ B.grading (F_C.K.deg i) := fun i ↦
    ⟨Submodule.zero_mem _, fun j ↦ by
      change TwistCol.ent F_C.K (TwistCol.gen F_C.K i) j ∈ _
      rw [TwistCol.ent_gen]; by_cases h : j = i
      · subst h; rw [Pi.single_eq_same, sub_self, F_C.f_eq]
        exact Env.pt_mem _ (C.idem_deg0 _) (C.idem_deg0 _)
      · rw [Pi.single_eq_of_ne h]; exact Submodule.zero_mem _⟩
  let ugQ (i : ι) : QC.M →ₗ[R] Yt.M :=
    { toFun := fun (q : Q.M) ↦ u.toFun (op (gQ i) • q)
      map_add' := fun (q₁ q₂ : Q.M) ↦ by rw [smul_add, map_add]
      map_smul' := fun r (q : Q.M) ↦ by rw [smul_comm, map_smul]; rfl }
  have hprojQ_d : ∀ (v : Fin C.numVertices) (q : QC.M),
      QC.d (op (C.idem v) • q) = op (C.idem v) • QC.d q :=
    fun v q ↦ d_op_idem_smul QC (C.idem_deg0 v) (C.idem_d v) q
  have hprojY_d : ∀ (v : Fin C.numVertices) (y : Yt.M),
      Yt.d (op (BS.idem v) • y) = op (BS.idem v) • Yt.d y :=
    fun v y ↦ d_op_idem_smul Yt (BS.idem_mem v) (BS.idem_d v) y
  have hstep : ∀ N : ℕ, ∃ (κ : ι → Yt.M →ₗ[R] Yt.M) (h : ι → QC.M →ₗ[R] Yt.M),
      ∀ i, wt i < N →
        (∀ p y, y ∈ Yt.grading p → κ i y ∈ Yt.grading (p + F_C.K.deg i)) ∧
        (∀ p q, q ∈ QC.grading p → h i q ∈ Yt.grading (p + (F_C.K.deg i - 1))) ∧
        (∀ y, κ i (op (BS.idem (F_C.vL i)) • y) = κ i y) ∧
        (∀ y, op (BS.idem (F_C.vR i)) • κ i y = κ i y) ∧
        (∀ q, h i (op (C.idem (F_C.vL i)) • q) = h i q) ∧
        (∀ q, op (BS.idem (F_C.vR i)) • h i q = h i q) ∧
        dRight Yt Yt (κ i) = fteRightMulLin Yt (φ.toAlgebraHom (F_C.ω i)) +
          ∑ j, sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ j)
            ((envMap φ).toAlgebraHom (F_C.K.δ j i)) ∧
        dRight QC Yt (h i) = (κ i).comp u.toFun - ugQ i -
          ∑ j, sandMap φ (F_C.K.deg j - 1) (h j) (F_C.K.δ j i) := by
    intro N; induction N with
    | zero => exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    | succ N ih =>
      obtain ⟨κ₀, h₀, hprop₀⟩ := ih
      have hδ_zero : ∀ j i, wt i = N → F_C.K.δ j i ≠ 0 → wt j < N := fun j i hi hne ↦ by
        have := hwt j i hne; omega
      have hlift : ∀ i, wt i = N →
          ∃ (ki : Yt.M →ₗ[R] Yt.M) (hi : QC.M →ₗ[R] Yt.M),
            (∀ p y, y ∈ Yt.grading p → ki y ∈ Yt.grading (p + F_C.K.deg i)) ∧
            (∀ p q, q ∈ QC.grading p → hi q ∈ Yt.grading (p + (F_C.K.deg i - 1))) ∧
            (∀ y, ki (op (BS.idem (F_C.vL i)) • y) = ki y) ∧
            (∀ y, op (BS.idem (F_C.vR i)) • ki y = ki y) ∧
            (∀ q, hi (op (C.idem (F_C.vL i)) • q) = hi q) ∧
            (∀ q, op (BS.idem (F_C.vR i)) • hi q = hi q) ∧
            dRight Yt Yt ki = fteRightMulLin Yt (φ.toAlgebraHom (F_C.ω i)) +
              ∑ j, sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ₀ j)
                ((envMap φ).toAlgebraHom (F_C.K.δ j i)) ∧
            dRight QC Yt hi = ki.comp u.toFun - ugQ i -
              ∑ j, sandMap φ (F_C.K.deg j - 1) (h₀ j) (F_C.K.δ j i) := by
        intro i hwi
        let ci : Yt.M →ₗ[R] Yt.M := fteRightMulLin Yt (φ.toAlgebraHom (F_C.ω i)) +
          ∑ j, sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ₀ j)
            ((envMap φ).toAlgebraHom (F_C.K.δ j i))
        let yi : QC.M →ₗ[R] Yt.M := ugQ i +
          ∑ j, sandMap φ (F_C.K.deg j - 1) (h₀ j) (F_C.K.δ j i)
        have hci_mem : ∀ p y, y ∈ Yt.grading p → ci y ∈ Yt.grading (p + (F_C.K.deg i + 1)) := fun p y hy ↦ by
          refine add_mem (Yt.smul_mem p _ y _ hy (φ.map_grading _ _ (F_C.ω_mem i))) ?_
          rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun j _ ↦ ?_
          by_cases hδ : F_C.K.δ j i = 0
          · rw [hδ, map_zero, map_zero]; exact Submodule.zero_mem _
          · exact Yt.mem_grading_congr (by omega)
              (sandMap_mem _ (hprop₀ j (hδ_zero j i hwi hδ)).1
                ((envMap φ).map_grading _ _ (F_C.K.δ_mem j i)) p y hy)
        have hyi_mem : ∀ p q, q ∈ QC.grading p → yi q ∈ Yt.grading (p + F_C.K.deg i) := fun p q hq ↦ by
          refine add_mem (u.map_grading _ _ (Q.smul_mem p _ q _ hq (hgQ_m i))) ?_
          rw [LinearMap.sum_apply]; refine Submodule.sum_mem _ fun j _ ↦ ?_
          by_cases hδ : F_C.K.δ j i = 0
          · rw [hδ, map_zero]; exact Submodule.zero_mem _
          · exact Yt.mem_grading_congr (by omega)
              (sandMap_mem _ (hprop₀ j (hδ_zero j i hwi hδ)).2.1 (F_C.K.δ_mem j i) p q hq)
        have hci_idem : (∀ y, ci (op (BS.idem (F_C.vL i)) • y) = ci y) ∧
            (∀ y, op (BS.idem (F_C.vR i)) • ci y = ci y) := by
          have hδS : ∀ j,
              (∀ y, sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ₀ j)
                  ((envMap φ).toAlgebraHom (F_C.K.δ j i)) (op (BS.idem (F_C.vL i)) • y) =
                sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ₀ j)
                  ((envMap φ).toAlgebraHom (F_C.K.δ j i)) y) ∧
              (∀ y, op (BS.idem (F_C.vR i)) • sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ₀ j)
                  ((envMap φ).toAlgebraHom (F_C.K.δ j i)) y =
                sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ₀ j)
                  ((envMap φ).toAlgebraHom (F_C.K.δ j i)) y) := fun j ↦
            sandMap_idem_right (DifferentialGradedAlgebra.idHom S) (BS.idem_mem _) (BS.idem_self _) (BS.idem_self _)
              (κ₀ j) ((envMap φ).map_grading _ _ (F_C.K.δ_mem j i)) (by
                rw [← hφ_idem, ← hφ_idem, ← envMap_pt, ← map_mul, ← F_C.f_eq, F_C.K.δ_right])
          refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
          · simp only [ci, LinearMap.add_apply, LinearMap.sum_apply]
            congr 1
            · dsimp only [fteRightMulLin, LinearMap.coe_mk, AddHom.coe_mk]
              rw [← mul_smul, ← op_mul, ← hφ_idem, ← map_mul, F_C.ω_left]
            · exact Finset.sum_congr rfl fun j _ ↦ (hδS j).1 y
          · simp only [ci, LinearMap.add_apply, LinearMap.sum_apply, smul_add, Finset.smul_sum]
            congr 1
            · dsimp only [fteRightMulLin, LinearMap.coe_mk, AddHom.coe_mk]
              rw [← mul_smul, ← op_mul, ← hφ_idem, ← map_mul, F_C.ω_right]
            · exact Finset.sum_congr rfl fun j _ ↦ (hδS j).2 y
        have hyi_idem : (∀ q, yi (op (C.idem (F_C.vL i)) • q) = yi q) ∧
            (∀ q, op (BS.idem (F_C.vR i)) • yi q = yi q) := by
          have hδC : ∀ j,
              (∀ q, sandMap φ (F_C.K.deg j - 1) (h₀ j) (F_C.K.δ j i) (op (C.idem (F_C.vL i)) • q) =
                sandMap φ (F_C.K.deg j - 1) (h₀ j) (F_C.K.δ j i) q) ∧
              (∀ q, op (BS.idem (F_C.vR i)) • sandMap φ (F_C.K.deg j - 1) (h₀ j) (F_C.K.δ j i) q =
                sandMap φ (F_C.K.deg j - 1) (h₀ j) (F_C.K.δ j i) q) := fun j ↦ by
            rw [← hφ_idem]
            exact sandMap_idem_right φ (C.idem_deg0 _) (C.idem_self _) (C.idem_self _)
              (h₀ j) (F_C.K.δ_mem j i) (F_C.f_eq i ▸ F_C.K.δ_right j i)
          refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
          · simp only [yi, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply]
            congr 1
            · change u.toFun (op (gQ i) • op (incl.toAlgebraHom (C.idem (F_C.vL i))) • (show Q.M from q)) =
                u.toFun (op (gQ i) • (show Q.M from q))
              rw [← mul_smul, ← op_mul, show incl.toAlgebraHom (C.idem (F_C.vL i)) * gQ i = gQ i from
                sqz_gen_left C.idem_deg0 C.idem_self F_C i]
            · exact Finset.sum_congr rfl fun j _ ↦ (hδC j).1 q
          · simp only [yi, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, smul_add, Finset.smul_sum]
            congr 1
            · change op (BS.idem (F_C.vR i)) • (show Yt.M from u.toFun (op (gQ i) • (show Q.M from q))) =
                u.toFun (op (gQ i) • (show Q.M from q))
              rw [← hφ_idem, ← show (show Yt.M from u.toFun (op (incl.toAlgebraHom (C.idem (F_C.vR i))) • (op (gQ i) • (show Q.M from q)))) =
                  op (φ.toAlgebraHom (C.idem (F_C.vR i))) • (show Yt.M from u.toFun (op (gQ i) • (show Q.M from q))) from u.map_smul _ _,
                ← mul_smul, ← op_mul, show gQ i * incl.toAlgebraHom (C.idem (F_C.vR i)) = gQ i from
                  sqz_gen_right C.idem_deg0 C.idem_self F_C i]
            · exact Finset.sum_congr rfl fun j _ ↦ (hδC j).2 q
        have hci_cl : dRight Yt Yt ci = 0 := by
          simp only [ci, dRight_add, dRight_fteRightMulLin, dRight_sum]
          have hterm : ∀ j, dRight Yt Yt (sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ₀ j)
              ((envMap φ).toAlgebraHom (F_C.K.δ j i))) =
              fteRightMulLin Yt (φ.toAlgebraHom (envAct C.toDGA (F_C.K.deg j + 1) (F_C.ω j) (F_C.K.δ j i))) +
              ∑ k, sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg k) (κ₀ k)
                ((envMap φ).toAlgebraHom (F_C.K.δ k j * F_C.K.δ j i)) +
              ((F_C.K.deg j).negOnePow : ℤ) • sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ₀ j)
                ((envMap φ).toAlgebraHom ((Env.E C.toDGA).d (F_C.K.δ j i))) := fun j ↦ by
            by_cases hδ : F_C.K.δ j i = 0
            · simp only [hδ, mul_zero, map_zero, dRight_zero, smul_zero, add_zero, Finset.sum_const_zero]
              ext y; simp [fteRightMulLin, MulOpposite.op_zero]
            · have hpj := hprop₀ j (hδ_zero j i hwi hδ)
              rw [dRight_sandMap _ hpj.1, hpj.2.2.2.2.2.2.1, sandMap_add_map, sandMap_sum_map,
                show sandMap (M := Yt) (N := Yt) (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j + 1)
                    (fteRightMulLin Yt (φ.toAlgebraHom (F_C.ω j))) ((envMap φ).toAlgebraHom (F_C.K.δ j i)) =
                  fteRightMulLin Yt (envActAlong S (DifferentialGradedAlgebra.idHom S).toAlgebraHom
                    (F_C.K.deg j + 1) (φ.toAlgebraHom (F_C.ω j)) ((envMap φ).toAlgebraHom (F_C.K.δ j i))) from
                  sandMap_fteRightMulLin (DifferentialGradedAlgebra.idHom S) Yt _ _ _,
                show envActAlong S (DifferentialGradedAlgebra.idHom S).toAlgebraHom
                    (F_C.K.deg j + 1) (φ.toAlgebraHom (F_C.ω j)) ((envMap φ).toAlgebraHom (F_C.K.δ j i)) =
                  envAct S (F_C.K.deg j + 1) (φ.toAlgebraHom (F_C.ω j)) ((envMap φ).toAlgebraHom (F_C.K.δ j i)) from rfl,
                ← envAct_map φ, ← (envMap φ).map_d]
              congr 1; congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [map_mul, show F_C.K.deg j + 1 = F_C.K.deg k + (F_C.K.deg j - F_C.K.deg k + 1) by omega,
                ← sandMap_mul _ _ _ ((envMap φ).map_grading _ _ (F_C.K.δ_mem k j))]
          rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib,
            Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          have hω : fteRightMulLin Yt (S.d (φ.toAlgebraHom (F_C.ω i))) +
              ∑ j, fteRightMulLin Yt (φ.toAlgebraHom (envAct C.toDGA (F_C.K.deg j + 1) (F_C.ω j) (F_C.K.δ j i))) = 0 := by
            rw [← φ.map_d]
            ext y; simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.zero_apply, fteRightMulLin,
              LinearMap.coe_mk, AddHom.coe_mk]
            have h1 := congrArg (fun a ↦ op (φ.toAlgebraHom a) • y) (F_C.ω_d i)
            simp only [map_add, map_sum, map_zero, MulOpposite.op_zero, zero_smul, MulOpposite.op_add, add_smul] at h1
            rw [show op (∑ x, φ.toAlgebraHom (envAct C.toDGA (F_C.K.deg x + 1) (F_C.ω x) (F_C.K.δ x i))) • y =
              ∑ x, op (φ.toAlgebraHom (envAct C.toDGA (F_C.K.deg x + 1) (F_C.ω x) (F_C.K.δ x i))) • y from by
              change MulOpposite.opAddEquiv _ • y = _; rw [map_sum, Finset.sum_smul]; rfl] at h1
            exact h1
          have hmc : (∑ k, ∑ j, sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg k) (κ₀ k)
                ((envMap φ).toAlgebraHom (F_C.K.δ k j * F_C.K.δ j i))) +
              (∑ k, ((F_C.K.deg k).negOnePow : ℤ) • sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg k) (κ₀ k)
                ((envMap φ).toAlgebraHom ((Env.E C.toDGA).d (F_C.K.δ k i)))) = 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [← map_sum, ← map_sum, ← map_zsmul, ← map_zsmul, ← map_add, ← map_add, F_C.K.mc k i,
              map_zero, map_zero]
          calc _ = (fteRightMulLin Yt (S.d (φ.toAlgebraHom (F_C.ω i))) +
                ∑ j, fteRightMulLin Yt (φ.toAlgebraHom (envAct C.toDGA (F_C.K.deg j + 1) (F_C.ω j) (F_C.K.δ j i)))) +
              ((∑ k, ∑ j, sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg k) (κ₀ k)
                ((envMap φ).toAlgebraHom (F_C.K.δ k j * F_C.K.δ j i))) +
              (∑ k, ((F_C.K.deg k).negOnePow : ℤ) • sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg k) (κ₀ k)
                ((envMap φ).toAlgebraHom ((Env.E C.toDGA).d (F_C.K.δ k i))))) := by abel
            _ = 0 := by rw [hω, hmc, add_zero]
        have hyi_d : dRight QC Yt yi = ci.comp u.toFun := by
          simp only [yi, dRight_add, dRight_sum]
          have hdg : dRight QC Yt (ugQ i) =
              (fteRightMulLin Yt (φ.toAlgebraHom (F_C.ω i))).comp u.toFun +
              ∑ j, sandMap φ (F_C.K.deg j) (ugQ j) (F_C.K.δ j i) := by
            change dRight Q Yt ((show Q.M →ₗ[R] Yt.M from u.toFun).comp (fteRightMulLin Q (gQ i))) = _
            rw [chain_comp_dRight (M := Q) (N := Q) (P := Yt) (u.toFun : Q.M →ₗ[R] Yt.M) (fun q ↦ LinearMap.congr_fun u.map_d q),
              dRight_fteRightMulLin Q (gQ i),
              sqz_d_gen_eq C.idem_deg0 F_C d hd_fst hd_snd hd_sq hd_mem hd_leib i]
            ext q
            simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sum_apply, fteRightMulLin,
              LinearMap.coe_mk, AddHom.coe_mk, MulOpposite.op_add, add_smul, map_add]
            congr 1
            · exact u.map_smul q (F_C.ω i)
            · rw [show op (∑ j, envActAlong C.toDGA incl.toAlgebraHom (F_C.K.deg j) (gQ j) (F_C.K.δ j i)) • q =
                ∑ j, op (envActAlong C.toDGA incl.toAlgebraHom (F_C.K.deg j) (gQ j) (F_C.K.δ j i)) • q from by
                change MulOpposite.opAddEquiv _ • q = _; rw [map_sum, Finset.sum_smul]; rfl, map_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              induction F_C.K.δ j i using Env.induction_pt C.toDGA generalizing q with
              | h0 => simp [MulOpposite.op_zero]
              | hadd _ _ h1 h2 =>
                simp only [map_add, MulOpposite.op_add, add_smul, LinearMap.add_apply, h1, h2]
              | hpt a _ r s hr _ =>
                rw [envActAlong_pt_of_mem C.toDGA incl.toAlgebraHom _ _ hr]
                refine Eq.trans ?_ (sandMap_pt_of_mem φ (F_C.K.deg j) (ugQ j) hr s q).symm
                change u.toFun (op (((a * F_C.K.deg j).negOnePow : ℤ) •
                  (incl.toAlgebraHom r * gQ j * incl.toAlgebraHom s)) • q) = _
                rw [show op (((a * F_C.K.deg j).negOnePow : ℤ) • _) = ((a * F_C.K.deg j).negOnePow : ℤ) • op _ from rfl,
                  smul_assoc, map_zsmul, op_mul, mul_smul, op_mul, mul_smul]
                congr 1; exact u.map_smul (show QC.M from op (gQ j) • op (incl.toAlgebraHom r) • q) s
          have hterm : ∀ j, dRight QC Yt (sandMap φ (F_C.K.deg j - 1) (h₀ j) (F_C.K.δ j i)) =
              (sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ₀ j)
                ((envMap φ).toAlgebraHom (F_C.K.δ j i))).comp u.toFun -
              sandMap φ (F_C.K.deg j) (ugQ j) (F_C.K.δ j i) -
              ∑ k, sandMap φ (F_C.K.deg k - 1) (h₀ k) (F_C.K.δ k j * F_C.K.δ j i) -
              ((F_C.K.deg j).negOnePow : ℤ) • sandMap φ (F_C.K.deg j - 1) (h₀ j)
                ((Env.E C.toDGA).d (F_C.K.δ j i)) := fun j ↦ by
            by_cases hδ : F_C.K.δ j i = 0
            · simp only [hδ, mul_zero, map_zero, dRight_zero, LinearMap.zero_comp, smul_zero,
                Finset.sum_const_zero, sub_zero]
            · have hpj := hprop₀ j (hδ_zero j i hwi hδ)
              rw [dRight_sandMap φ hpj.2.1, show F_C.K.deg j - 1 + 1 = F_C.K.deg j by omega,
                hpj.2.2.2.2.2.2.2, sandMap_sub_map, sandMap_sub_map, sandMap_sum_map,
                sandMap_comp_right φ (DifferentialGradedAlgebra.idHom S) u, fte_negOnePow_sub_one,
                neg_smul, ← sub_eq_add_neg]
              congr 1; congr 1
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [show F_C.K.deg j = (F_C.K.deg k - 1) + (F_C.K.deg j - F_C.K.deg k + 1) by omega,
                ← sandMap_mul φ _ _ (F_C.K.δ_mem k j)]
          rw [hdg, Finset.sum_congr rfl fun j _ ↦ hterm j]
          have hsc : ∀ (f : ι → Yt.M →ₗ[R] Yt.M), (∑ j, f j).comp u.toFun = ∑ j, (f j).comp u.toFun := fun f ↦
            LinearMap.ext fun _ ↦ by simp [LinearMap.sum_apply]
          simp only [ci, LinearMap.add_comp, hsc, Finset.sum_sub_distrib]
          have hmc : (∑ k, ∑ j, sandMap φ (F_C.K.deg k - 1) (h₀ k) (F_C.K.δ k j * F_C.K.δ j i)) +
              (∑ k, ((F_C.K.deg k).negOnePow : ℤ) • sandMap φ (F_C.K.deg k - 1) (h₀ k)
                ((Env.E C.toDGA).d (F_C.K.δ k i))) = 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun k _ ↦ ?_
            rw [← map_sum, ← map_zsmul, ← map_add, F_C.K.mc k i, map_zero]
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun j k ↦ sandMap φ (F_C.K.deg k - 1) (h₀ k) (F_C.K.δ k j * F_C.K.δ j i))]
          have hcancel : ∀ a b c d e : QC.M →ₗ[R] Yt.M, d + e = 0 →
              (a + b) + (c - b - d - e) = a + c := fun a b c d e hde ↦ by
            calc (a + b) + (c - b - d - e) = (a + c) - (d + e) := by abel
              _ = a + c := by rw [hde, sub_zero]
          exact hcancel _ _ _ _ _ hmc
        -- Restrict `ci, yi` to vertex corners and invoke `exists_lift_of_homotopyEquiv`
        obtain ⟨vc, hvu, huv⟩ := hinv (F_C.vL i)
        let W := idemCorner Yt (BS.idem (F_C.vR i)) (BS.idem_mem _) (BS.idem_d _)
        let YL := idemCorner YtC (C.idem (F_C.vL i)) (C.idem_deg0 _) (C.idem_d _)
        let QL := idemCorner QC (C.idem (F_C.vL i)) (C.idem_deg0 _) (C.idem_d _)
        let ci_sub : YL.M →ₗ[R] W.M :=
          { toFun := fun y ↦ ⟨ci y.1, hci_idem.2 y.1⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add ci _ _)
            map_smul' := fun r _ ↦ Subtype.ext (map_smul ci r _) }
        let yi_sub : QL.M →ₗ[R] W.M :=
          { toFun := fun q ↦ ⟨yi q.1, hyi_idem.2 q.1⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add yi _ _)
            map_smul' := fun r _ ↦ Subtype.ext (map_smul yi r _) }
        obtain ⟨k_sub, h_sub, hk_m, hh_m, hk_d, hh_d⟩ := exists_lift_of_homotopyEquiv
          (idemCornerMap u (C.idem (F_C.vL i)) (C.idem_deg0 _) (C.idem_d _)) vc hvu huv
          (c := ci_sub) (y := yi_sub)
          (fun p y hy ↦ hci_mem p y.1 hy)
          (dRight_eq_iff.mpr fun p y hy ↦ Subtype.ext (by
            have h := dRight_eq_iff.mp hci_cl p y.1 hy
            change Yt.d (ci y.1) = ci (Yt.d y.1) + (p.negOnePow : ℤ) • (0 : Yt.M)
            exact h))
          (fun p q hq ↦ hyi_mem p q.1 hq)
          (dRight_eq_iff.mpr fun p q hq ↦ Subtype.ext (by
            have h := dRight_eq_iff.mp hyi_d p q.1 hq
            change Yt.d (yi q.1) = yi (QC.d q.1) + (p.negOnePow : ℤ) • ci (u.toFun q.1)
            exact h))
        let ki : Yt.M →ₗ[R] Yt.M :=
          { toFun := fun y ↦ (k_sub ⟨op (BS.idem (F_C.vL i)) • y, by
              change op (φ.toAlgebraHom (C.idem (F_C.vL i))) • op (BS.idem (F_C.vL i)) • y = _
              rw [hφ_idem, ← mul_smul, ← op_mul, BS.idem_self]⟩).1
            map_add' := fun y₁ y₂ ↦
              (congrArg (fun z : YL.M ↦ (k_sub z).1) (Subtype.ext (smul_add _ y₁ y₂))).trans
                (congrArg Subtype.val (map_add k_sub _ _))
            map_smul' := fun r y ↦
              (congrArg (fun z : YL.M ↦ (k_sub z).1) (Subtype.ext (smul_comm _ r y))).trans
                (congrArg Subtype.val (map_smul k_sub r _)) }
        let hi : QC.M →ₗ[R] Yt.M :=
          { toFun := fun q ↦ (h_sub ⟨op (C.idem (F_C.vL i)) • q, by
              change op _ • op _ • q = _; rw [← mul_smul, ← op_mul, C.idem_self]⟩).1
            map_add' := fun q₁ q₂ ↦
              (congrArg (fun z : QL.M ↦ (h_sub z).1) (Subtype.ext (smul_add _ q₁ q₂))).trans
                (congrArg Subtype.val (map_add h_sub _ _))
            map_smul' := fun r q ↦
              (congrArg (fun z : QL.M ↦ (h_sub z).1) (Subtype.ext (smul_comm _ r q))).trans
                (congrArg Subtype.val (map_smul h_sub r _)) }
        refine ⟨ki, hi,
          fun p y hy ↦ hk_m p _ (Yt.mem_grading_congr (by omega) (Yt.smul_mem p 0 y _ hy (BS.idem_mem _))),
          fun p q hq ↦ hh_m p _ (QC.mem_grading_congr (by omega) (QC.smul_mem p 0 q _ hq (C.idem_deg0 _))),
          fun y ↦ congrArg (fun z : YL.M ↦ (k_sub z).1) (Subtype.ext (by
            change op (BS.idem (F_C.vL i)) • op (BS.idem (F_C.vL i)) • y = op (BS.idem (F_C.vL i)) • y
            rw [← mul_smul, ← op_mul, BS.idem_self])),
          fun y ↦ (k_sub _).2,
          fun q ↦ congrArg (fun z : QL.M ↦ (h_sub z).1) (Subtype.ext (by
            change op (C.idem (F_C.vL i)) • op (C.idem (F_C.vL i)) • q = op (C.idem (F_C.vL i)) • q
            rw [← mul_smul, ← op_mul, C.idem_self])),
          fun q ↦ (h_sub _).2,
          dRight_eq_iff.mpr fun p y hy ↦ by
            have h := congrArg Subtype.val (dRight_eq_iff.mp hk_d p
              ⟨op (BS.idem (F_C.vL i)) • y, by
                change op (φ.toAlgebraHom (C.idem (F_C.vL i))) • op (BS.idem (F_C.vL i)) • y = _
                rw [hφ_idem, ← mul_smul, ← op_mul, BS.idem_self]⟩
              (Yt.mem_grading_congr (by omega) (Yt.smul_mem p 0 y _ hy (BS.idem_mem _))))
            change Yt.d (ki y) = (k_sub ⟨Yt.d (op (BS.idem (F_C.vL i)) • y), _⟩).1 +
              (p.negOnePow : ℤ) • ci (op (BS.idem (F_C.vL i)) • y) at h
            rw [show (k_sub ⟨Yt.d (op (BS.idem (F_C.vL i)) • y), _⟩).1 = ki (Yt.d y) from
                congrArg (fun z : YL.M ↦ (k_sub z).1) (Subtype.ext (hprojY_d (F_C.vL i) y)),
              hci_idem.1 y] at h; exact h,
          dRight_eq_iff.mpr fun p q hq ↦ by
            have h := congrArg Subtype.val (dRight_eq_iff.mp hh_d p
              ⟨op (C.idem (F_C.vL i)) • q, by
                change op _ • op _ • q = _; rw [← mul_smul, ← op_mul, C.idem_self]⟩
              (QC.mem_grading_congr (by omega) (QC.smul_mem p 0 q _ hq (C.idem_deg0 _))))
            change Yt.d (hi q) = (h_sub ⟨QC.d (op (C.idem (F_C.vL i)) • q), _⟩).1 +
              (p.negOnePow : ℤ) • ((k_sub ⟨u.toFun (op (C.idem (F_C.vL i)) • q), _⟩).1 -
                yi (op (C.idem (F_C.vL i)) • q)) at h
            rw [show (h_sub ⟨QC.d (op (C.idem (F_C.vL i)) • q), _⟩).1 = hi (QC.d q) from
                congrArg (fun z : QL.M ↦ (h_sub z).1) (Subtype.ext (hprojQ_d (F_C.vL i) q)),
              hyi_idem.1 q] at h
            have huq : (k_sub ⟨u.toFun (op (C.idem (F_C.vL i)) • q), by
                change op (C.idem (F_C.vL i)) • u.toFun (op (C.idem (F_C.vL i)) • q) = _
                rw [← u.map_smul, ← mul_smul, ← op_mul, C.idem_self]⟩).1 = ki (u.toFun q) :=
              congrArg (fun z : YL.M ↦ (k_sub z).1)
                (Subtype.ext (by dsimp only; rw [← hφ_idem]; exact u.map_smul q (C.idem (F_C.vL i))))
            rw [huq] at h
            exact h.trans (by
              change hi (QC.d q) + (p.negOnePow : ℤ) • (ki (u.toFun q) - (ugQ i q + (∑ j, sandMap φ (F_C.K.deg j - 1) (h₀ j) (F_C.K.δ j i)) q)) =
                hi (QC.d q) + (p.negOnePow : ℤ) • (ki (u.toFun q) - ugQ i q - (∑ j, sandMap φ (F_C.K.deg j - 1) (h₀ j) (F_C.K.δ j i)) q)
              rw [sub_add_eq_sub_sub])⟩
      refine ⟨fun i ↦ if hi : wt i = N then (hlift i hi).choose else κ₀ i,
        fun i ↦ if hi : wt i = N then (hlift i hi).choose_spec.choose else h₀ i,
        fun i hi ↦ ?_⟩
      by_cases hlt : wt i < N
      · have hne : wt i ≠ N := by omega
        have hp := hprop₀ i hlt
        simp only [dite_eq_right hne]
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, ?_, ?_⟩
        · rw [hp.2.2.2.2.2.2.1]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hδ : F_C.K.δ j i = 0
          · rw [hδ, map_zero, map_zero, map_zero]
          · rw [dite_eq_right (by have := hwt j i hδ; omega)]
        · rw [hp.2.2.2.2.2.2.2]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hδ : F_C.K.δ j i = 0
          · rw [hδ, map_zero, map_zero]
          · rw [dite_eq_right (by have := hwt j i hδ; omega)]
      · have heq : wt i = N := by omega
        have hp := (hlift i heq).choose_spec.choose_spec
        simp only [dite_eq_left heq]
        refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, ?_, ?_⟩
        · rw [hp.2.2.2.2.2.2.1]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hδ : F_C.K.δ j i = 0
          · rw [hδ, map_zero, map_zero, map_zero]
          · rw [dite_eq_right (by have := hwt j i hδ; omega)]
        · rw [hp.2.2.2.2.2.2.2]; congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hδ : F_C.K.δ j i = 0
          · rw [hδ, map_zero, map_zero]
          · rw [dite_eq_right (by have := hwt j i hδ; omega)]
  obtain ⟨κ, h, hprop_all⟩ := hstep (1 + Finset.univ.sup wt)
  have hprop := fun i ↦ hprop_all i (by have := Finset.le_sup (f := wt) (Finset.mem_univ i); omega)
  -- Build strict right DG `T`-module `Z` extending `Yt` via `freeExtLiftAlgHom`
  let oldAct : S.A →ₐ[R] (Module.End R Yt.M)ᵐᵒᵖ :=
    { toFun := fun a ↦ op (fteRightMulLin Yt a)
      map_one' := unop_injective (LinearMap.ext fun y ↦ one_smul _ y)
      map_mul' := fun a b ↦ unop_injective (LinearMap.ext fun y ↦ by
        change op (a * b) • y = op b • op a • y; rw [op_mul, mul_smul])
      map_zero' := unop_injective (LinearMap.ext fun y ↦ zero_smul _ y)
      map_add' := fun a b ↦ unop_injective (LinearMap.ext fun y ↦ by
        change op (a + b) • y = op a • y + op b • y; rw [MulOpposite.op_add, add_smul])
      commutes' := fun r ↦ unop_injective (LinearMap.ext fun y ↦ op_algebraMap_smul Yt r y) }
  let ρ : T.A →ₐ[R] (Module.End R Yt.M)ᵐᵒᵖ :=
    freeExtLiftAlgHom (B := BS) (F := F_S) oldAct (fun i ↦ op (κ i))
      (fun i ↦ unop_injective (LinearMap.ext fun y ↦ (hprop i).2.2.1 y))
      (fun i ↦ unop_injective (LinearMap.ext fun y ↦ (hprop i).2.2.2.1 y))
  have hρ_incl : ∀ (a : S.A) (y : Yt.M), (ρ (ιS.toAlgebraHom a)).unop y = op a • y := fun a y ↦ by
    rw [freeExtLiftAlgHom_incl]; rfl
  have hρ_gen : ∀ (i : ι) (y : Yt.M), (ρ (freeExtGen BS F_S i)).unop y = κ i y := fun i y ↦ by
    rw [freeExtLiftAlgHom_gen]; rfl
  have hword_mem : ∀ (w : ExtIdx BS F_S) (m : ℤ) (y : Yt.M), y ∈ Yt.grading m →
      (ρ (freeExtOfWord BS F_S w)).unop y ∈ Yt.grading (m + w.2.2.deg) := by
    intro ⟨u, v, w⟩; induction w with
    | base b =>
      intro m y hy
      rw [show (freeExtOfWord BS F_S ⟨BS.bLeft b, BS.bRight b, .base b⟩ : T.A) =
          ιS.toAlgebraHom (BS.basis b) from (freeExtOfS_basis (F := F_S) b).symm, hρ_incl]
      exact Yt.smul_mem m _ y _ hy (BS.basis_mem b)
    | cons b i hb rest ih =>
      intro m y hy
      let wA : T.A := freeExtOfWord BS F_S ⟨BS.bLeft b, _, .cons b i hb rest⟩
      let gA : T.A := freeExtGen BS F_S i
      let rA : T.A := freeExtOfWord BS F_S ⟨F_S.vR i, _, rest⟩
      have hw : wA = ιS.toAlgebraHom (BS.basis b) * gA * rA := by
        haveI := freeExtRing BS F_S
        exact (freeExtOfWord_cons_eq b i hb rest).trans (freeExtConsS_eq_mul BS F_S i _ _)
      change (ρ wA).unop y ∈ Yt.grading _
      rw [hw, map_mul, map_mul, unop_mul, unop_mul, Module.End.mul_apply, Module.End.mul_apply,
        hρ_incl, show (ρ gA).unop = κ i from LinearMap.ext (hρ_gen i)]
      exact Yt.mem_grading_congr (by have : F_S.K.deg i = F_C.K.deg i := rfl; simp [ExtWord.deg]; omega)
        (ih _ _ ((hprop i).1 _ _ (Yt.smul_mem m _ y _ hy (BS.basis_mem b))))
  have hword_leib : ∀ (w : ExtIdx BS F_S) (m : ℤ) (y : Yt.M), y ∈ Yt.grading m →
      Yt.d ((ρ (freeExtOfWord BS F_S w)).unop y) =
        (ρ (freeExtOfWord BS F_S w)).unop (Yt.d y) +
          (m.negOnePow : ℤ) • (ρ (T.d (freeExtOfWord BS F_S w))).unop y := by
    have hdg : ∀ (i : ι) (p : ℤ) (z : Yt.M), z ∈ Yt.grading p →
        Yt.d ((ρ (freeExtGen BS F_S i)).unop z) =
          (ρ (freeExtGen BS F_S i)).unop (Yt.d z) +
            (p.negOnePow : ℤ) • (ρ (T.d (freeExtGen BS F_S i))).unop z := by
      intro i p z hz
      rw [hρ_gen, hρ_gen, dRight_eq_iff.mp (hprop i).2.2.2.2.2.2.1 p z hz, freeExtGen_d BS F_S i]
      congr 2
      simp only [map_add, map_sum, MulOpposite.unop_add, LinearMap.add_apply, LinearMap.sum_apply,
        hρ_incl, fteRightMulLin, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum_unop : ∀ (s : Finset ι) (f : ι → (Module.End R Yt.M)ᵐᵒᵖ),
          (∑ j ∈ s, f j).unop z = ∑ j ∈ s, (f j).unop z := fun s f ↦ by
        change (MulOpposite.opAddEquiv.symm (∑ j ∈ s, f j)) z = _; rw [map_sum, LinearMap.sum_apply]; rfl
      change _ + _ = (ρ (ιS.toAlgebraHom (F_S.ω i))).unop z +
        (∑ j, ρ (envAct T (F_S.K.deg j) (freeExtGen BS F_S j)
          ((envMap ιS).toAlgebraHom (F_S.K.δ j i)))).unop z
      rw [hsum_unop]
      refine congrArg₂ (· + ·) (by rw [hρ_incl]; rfl) (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [← envActAlong_eq_envAct_envMap]
      change sandMap (DifferentialGradedAlgebra.idHom S) (F_C.K.deg j) (κ j) (F_S.K.δ j i) z = _
      induction F_S.K.δ j i using Env.induction_pt S generalizing z with
      | h0 => simp [map_zero]
      | hadd _ _ h1 h2 =>
        simp only [map_add, LinearMap.add_apply, MulOpposite.unop_add]
        rw [h1 z hz hsum_unop, h2 z hz hsum_unop]
      | hpt a _ r s hr _ =>
        rw [sandMap_pt_of_mem _ _ _ hr, envActAlong_pt_of_mem S ιS.toAlgebraHom _ _ hr,
          map_zsmul, map_mul, map_mul]
        change ((a * F_C.K.deg j).negOnePow : ℤ) • (op s • κ j (op r • z)) =
          ((a * F_C.K.deg j).negOnePow : ℤ) •
            ((ρ (ιS.toAlgebraHom s)).unop ((ρ (freeExtGen BS F_S j)).unop ((ρ (ιS.toAlgebraHom r)).unop z)))
        rw [hρ_incl, hρ_gen, hρ_incl]
    intro ⟨u, v, w⟩; induction w with
    | base b =>
      intro m y hy
      rw [show (freeExtOfWord BS F_S ⟨BS.bLeft b, BS.bRight b, .base b⟩ : T.A) =
          ιS.toAlgebraHom (BS.basis b) from (freeExtOfS_basis (F := F_S) b).symm,
        ← ιS.map_d, hρ_incl, hρ_incl, hρ_incl]
      exact Yt.leibniz m _ y _ hy (BS.basis_mem b)
    | cons b i hb rest ih =>
      intro m y hy
      let wA : T.A := freeExtOfWord BS F_S ⟨BS.bLeft b, _, .cons b i hb rest⟩
      let rA : T.A := freeExtOfWord BS F_S ⟨F_S.vR i, _, rest⟩
      have hw : wA = (ιS.toAlgebraHom (BS.basis b) * freeExtGen BS F_S i) * rA := by
        haveI := freeExtRing BS F_S
        exact (freeExtOfWord_cons_eq b i hb rest).trans (freeExtConsS_eq_mul BS F_S i _ _)
      change Yt.d ((ρ wA).unop y) = (ρ wA).unop (Yt.d y) + (m.negOnePow : ℤ) • (ρ (T.d wA)).unop y
      have h1m : op (BS.basis b) • y ∈ Yt.grading (m + BS.bDeg b) := Yt.smul_mem m _ y _ hy (BS.basis_mem b)
      have h2m : κ i (op (BS.basis b) • y) ∈ Yt.grading (m + BS.bDeg b + F_C.K.deg i) := (hprop i).1 _ _ h1m
      rw [hw, T.leibniz (BS.bDeg b + F_S.K.deg i) rest.deg _ rA
          (SetLike.mul_mem_graded (ιS.map_grading _ _ (BS.basis_mem b)) (freeExtGen_mem BS F_S i))
          (show rA ∈ T.grading rest.deg from freeExtOfWord_mem _),
        T.leibniz (BS.bDeg b) (F_S.K.deg i) _ _ (ιS.map_grading _ _ (BS.basis_mem b)) (freeExtGen_mem BS F_S i),
        ← ιS.map_d]
      have hzu : ∀ (c : ℤ) (a : (Module.End R Yt.M)ᵐᵒᵖ), (c • a).unop = c • a.unop := fun _ _ ↦ rfl
      simp only [map_mul, map_add, map_zsmul, add_mul, smul_mul_assoc, unop_mul, MulOpposite.unop_add,
        hzu, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply]
      rw [ih (m + BS.bDeg b + F_C.K.deg i) _ (by rw [hρ_gen, hρ_incl]; exact h2m),
        hdg i (m + BS.bDeg b) _ (by rw [hρ_incl]; exact h1m),
        hρ_incl, hρ_incl, Yt.leibniz m (BS.bDeg b) y _ hy (BS.basis_mem b)]
      simp only [map_add, map_zsmul, smul_add, smul_smul, ← Units.val_mul, ← Int.negOnePow_add, hρ_incl]
      have hs1 : ((m + BS.bDeg b + F_C.K.deg i).negOnePow : ℤ) =
          ((m + (BS.bDeg b + F_C.K.deg i)).negOnePow : ℤ) := by rw [add_assoc]
      rw [hs1]; abel
  let rmodZ : Module T.Aᵐᵒᵖ Yt.M :=
    Module.compHom Yt.M ((RingEquiv.opOp (Module.End R Yt.M)).symm.toRingHom.comp (RingHom.op ρ.toRingHom))
  haveI : IsScalarTower R T.Aᵐᵒᵖ Yt.M := by
    letI := rmodZ; exact ⟨fun r a y ↦ by
      change (ρ (r • a.unop)).unop y = r • (ρ a.unop).unop y; rw [map_smul]; rfl⟩
  let Z : DifferentialGradedModule.{0, 0, 0} T :=
    { M := Yt.M
      addCommGroup := Yt.addCommGroup
      module := Yt.module
      rmodule := rmodZ
      isScalarTower := inferInstance
      grading := Yt.grading
      smul_mem := fun m k y a hy ha ↦ by
        change (ρ a).unop y ∈ Yt.grading (m + k)
        let a0 : ExtCarrier BS F_S := a
        change (ρ a0).unop y ∈ Yt.grading (m + k)
        rw [← Finsupp.sum_single a0, Finsupp.sum, map_sum]
        change (MulOpposite.opAddEquiv.symm (∑ w ∈ a0.support, ρ (Finsupp.single w (a0 w)))) y ∈ _
        rw [map_sum, LinearMap.sum_apply]
        refine Submodule.sum_mem _ fun w hw ↦ ?_
        rw [show Finsupp.single w (a0 w) = a0 w • freeExtOfWord BS F_S w by simp [freeExtOfWord],
          map_smul]
        exact Submodule.smul_mem _ _ ((show m + w.2.2.deg = m + k by have := ha w hw; omega) ▸ hword_mem w m y hy)
      d := Yt.d
      d_comp_d := Yt.d_comp_d
      d_mem := Yt.d_mem
      leibniz := fun m k y a hy ha ↦ by
        change Yt.d ((ρ a).unop y) = (ρ a).unop (Yt.d y) + (m.negOnePow : ℤ) • (ρ (T.d a)).unop y
        let a0 : ExtCarrier BS F_S := a
        change Yt.d ((ρ a0).unop y) = (ρ a0).unop (Yt.d y) + (m.negOnePow : ℤ) • (ρ (T.d a0)).unop y
        rw [← Finsupp.sum_single a0, Finsupp.sum, map_sum, map_sum, map_sum]
        have hsu : ∀ (f : ExtIdx BS F_S → (Module.End R Yt.M)ᵐᵒᵖ) (z : Yt.M),
            (∑ w ∈ a0.support, f w).unop z = ∑ w ∈ a0.support, (f w).unop z := fun f z ↦ by
          change (MulOpposite.opAddEquiv.symm (∑ w ∈ a0.support, f w)) z = _
          rw [map_sum, LinearMap.sum_apply]; rfl
        rw [hsu, hsu, hsu, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [show Finsupp.single w (a0 w) = a0 w • freeExtOfWord BS F_S w by simp [freeExtOfWord],
          map_smul, map_smul, map_smul]
        change Yt.d (a0 w • (ρ (freeExtOfWord BS F_S w)).unop y) =
          a0 w • (ρ (freeExtOfWord BS F_S w)).unop (Yt.d y) +
          (m.negOnePow : ℤ) • (a0 w • (ρ (T.d (freeExtOfWord BS F_S w))).unop y)
        rw [map_smul, hword_leib w m y hy, smul_add, smul_comm (m.negOnePow : ℤ) (a0 w)] }
  -- Construct strict `B`-module QI `Φ : coneModule (indSqzAlpha Q) ⟶ restrictScalars ψ Z`
  let ZB := restrictScalars ψ Z
  let uZ : QC ⟶ restrictScalars incl ZB :=
    { toFun := u.toFun
      map_smul := fun q c ↦ by
        change u.toFun (op c • q) = (ρ (ψ.toAlgebraHom (incl.toAlgebraHom c))).unop (u.toFun q)
        rw [show ψ.toAlgebraHom (incl.toAlgebraHom c) = ιS.toAlgebraHom (φ.toAlgebraHom c) from
          congrArg (fun f : C.toDGA.Hom T ↦ f.toAlgebraHom c) hcomm, hρ_incl]
        exact u.map_smul q c
      map_grading := u.map_grading
      map_d := u.map_d }
  let uBar := indSqzLift C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib uZ
  have hhL_Z : ∀ i q, h i (op (C.idem (F_C.vL i)) • q) = h i q := fun i ↦ (hprop i).2.2.2.2.1
  have hhR_Z : ∀ i q, ZB.rmodule.toSMul.smul (op (incl.toAlgebraHom (C.idem (F_C.vR i)))) (h i q) = h i q := fun i q ↦ by
    change (ρ (ψ.toAlgebraHom (incl.toAlgebraHom (C.idem (F_C.vR i))))).unop (h i q) = h i q
    rw [show ψ.toAlgebraHom (incl.toAlgebraHom (C.idem (F_C.vR i))) = ιS.toAlgebraHom (φ.toAlgebraHom (C.idem (F_C.vR i))) from
        congrArg (fun f : C.toDGA.Hom T ↦ f.toAlgebraHom _) hcomm, hφ_idem, hρ_incl]
    exact (hprop i).2.2.2.2.2.1 q
  let Hlin := teEval C.idem_deg0 C.idem_d C.idem_self F_C incl QC (N := ZB)
    (fun i ↦ (h i).comp (fdParity QC))
  have hHaux := teHomOfFamily_aux C.idem_deg0 C.idem_d C.idem_self F_C incl QC (N := ZB)
    (fun i ↦ (h i).comp (fdParity QC)) (-1)
    (fun i p q hq ↦ Yt.mem_grading_congr (by omega) ((hprop i).2.1 p _ (fdParity_mem QC hq)))
    (fun i q ↦ by
      induction q using DirectSum.Decomposition.inductionOn QC.grading with
      | zero => simp [smul_zero]
      | add _ _ h1 h2 => simp only [smul_add, map_add, h1, h2]
      | @homogeneous p q =>
        have hq' : op (C.idem (F_C.vL i)) • q.1 ∈ QC.grading p := by
          simpa using QC.smul_mem p 0 q.1 _ q.2 (C.idem_deg0 _)
        change h i (fdParity QC (op (C.idem (F_C.vL i)) • q.1)) = h i (fdParity QC q.1)
        rw [fdParity_of_mem QC q.2, fdParity_of_mem QC hq', map_zsmul, map_zsmul, hhL_Z])
    (fun i q ↦ hhR_Z i _)
  let αQ := indSqzAlpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Q
  letI : Module B.Aᵐᵒᵖ ZB.M := ZB.rmodule
  letI : Module B.Aᵐᵒᵖ (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).M :=
    (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).rmodule
  letI : Module B.Aᵐᵒᵖ (twistExtMod C.idem_deg0 C.idem_d C.idem_self F_C incl QC).M :=
    (twistExtMod C.idem_deg0 C.idem_d C.idem_self F_C incl QC).rmodule
  let Φ : coneModule αQ ⟶ ZB :=
    { toFun := uBar.toFun.comp (LinearMap.fst R _ _) - Hlin.comp (LinearMap.snd R _ _)
      map_smul := fun ⟨l, k⟩ b ↦ by
        change uBar.toFun (op b • l) - Hlin (op b • k) = op b • (uBar.toFun l - Hlin k)
        rw [uBar.map_smul, teEval_smul, smul_sub]
      map_grading := fun p ⟨l, k⟩ hlk ↦
        sub_mem (uBar.map_grading p l ((coneGrading_mem p _).mp hlk).1)
          (Yt.mem_grading_congr (by omega) (hHaux.1 (p + 1) k ((coneGrading_mem p _).mp hlk).2))
      map_d := LinearMap.ext fun ⟨l, k⟩ ↦ by
        change uBar.toFun ((indSqzMod _ _ _ _ _ _ _ _ _ _ _ QC).d l + αQ.toFun k) -
            Hlin (-(twistExtMod _ _ _ _ _ QC).d k) =
          ZB.d (uBar.toFun l - Hlin k)
        rw [map_add, map_neg, sub_neg_eq_add, map_sub,
          show uBar.toFun ((indSqzMod _ _ _ _ _ _ _ _ _ _ _ QC).d l) = ZB.d (uBar.toFun l) from
            LinearMap.congr_fun uBar.map_d l]
        have hα_u : uBar.toFun (αQ.toFun k) = -(ZB.d (Hlin k) + Hlin ((twistExtMod _ _ _ _ _ QC).d k)) := by
          rw [teEval_homotopy_eq C.idem_deg0 C.idem_d C.idem_self F_C incl QC (N := ZB) h
            (fun i ↦ (hprop i).2.1) hhL_Z hhR_Z k]
          induction k using te_induction C.idem_deg0 C.idem_d C.idem_self F_C incl QC with
          | h0 => simp
          | hadd _ _ h1 h2 =>
            rw [map_add, map_add, map_add, neg_add, h1, h2]
          | hsingle i mv yv =>
            dsimp only [αQ, indSqzAlpha, teHomOfFamily]
            rw [teEval_single, uBar.map_smul, teEval_single, ← smul_neg]
            congr 1
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, LinearMap.sum_apply]
            rw [map_sub, uBar.map_smul]
            change uBar.toFun (show (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).M from
                  (show QC.M from op (gQ i) • (show Q.M from mv.1), 0)) -
                op (gQ i) • uBar.toFun (show (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).M from (mv.1, 0)) = _
            rw [show uBar.toFun (show (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).M from
                  (show QC.M from op (gQ i) • (show Q.M from mv.1), 0)) =
                  u.toFun (show QC.M from op (gQ i) • (show Q.M from mv.1)) from
                indSqzLiftLin_zero _ _ _ _ _ _ _ _ _ _ _ uZ.toFun _,
              show uBar.toFun (show (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).M from (mv.1, 0)) =
                  u.toFun mv.1 from
                indSqzLiftLin_zero _ _ _ _ _ _ _ _ _ _ _ uZ.toFun _]
            have hκ_act : op (gQ i) • (show ZB.M from u.toFun mv.1) = κ i (u.toFun mv.1) := by
              change (ρ (ψ.toAlgebraHom (gQ i))).unop (u.toFun mv.1) = _
              rw [hgen i, hρ_gen]
            rw [hκ_act, show dRight QC ZB (h i) = dRight QC Yt (h i) from rfl, (hprop i).2.2.2.2.2.2.2]
            have hsand_eq : ∀ j, sandMap (M := QC) (N := ZB) incl (F_C.K.deg j - 1) (h j) (F_C.K.δ j i) =
                sandMap (M := QC) (N := Yt) φ (F_C.K.deg j - 1) (h j) (F_C.K.δ j i) := fun j ↦ by
              ext q
              induction F_C.K.δ j i using Env.induction_pt C.toDGA generalizing q with
              | h0 => simp [map_zero]; rfl
              | hadd _ _ h1 h2 =>
                rw [map_add, LinearMap.add_apply, h1 q, h2 q, map_add]; rfl
              | hpt a _ r s hr _ =>
                rw [sandMap_pt_of_mem incl _ _ hr]
                refine Eq.trans ?_ (sandMap_pt_of_mem φ (F_C.K.deg j - 1) (h j) hr s q).symm
                congr 1
                change (ρ (ψ.toAlgebraHom (incl.toAlgebraHom s))).unop _ = op (φ.toAlgebraHom s) • _
                rw [show ψ.toAlgebraHom (incl.toAlgebraHom s) = ιS.toAlgebraHom (φ.toAlgebraHom s) from
                  congrArg (fun f : C.toDGA.Hom T ↦ f.toAlgebraHom s) hcomm, hρ_incl]; rfl
            simp only [hsand_eq]
            change (show Yt.M from u.toFun (op (gQ i) • (show Q.M from mv.1))) - κ i (u.toFun mv.1) =
              -((κ i (u.toFun mv.1) - (show Yt.M from u.toFun (op (gQ i) • (show Q.M from mv.1))) -
                  (∑ j, sandMap φ (F_C.K.deg j - 1) (h j) (F_C.K.δ j i)) mv.1) +
                (∑ j, sandMap φ (F_C.K.deg j - 1) (h j) (F_C.K.δ j i)) mv.1)
            abel
        rw [hα_u]; abel }
  -- Verify `Φ` is a QI via the `R`-chain map `σ q := ((q, 0), 0)`
  let qQ := coneToQuotHom αQ
    (indSqzAug C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Q)
    (indSqzAug_comp_alpha C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Q)
  haveI hqQ_qi : IsIso ((toDerivedCategory' B).map qQ) :=
    indSqz_coneToQuot_isIso C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Q
  let σ : restrictScalars (baseHom B) Q ⟶ restrictScalars (baseHom B) (coneModule αQ) :=
    { toFun :=
        { toFun := fun q ↦ ((q, 0), 0)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      map_smul := fun (q : Q.M) (r : R) ↦ by
        change ((op (algebraMap R B.A r) • q, 0), 0) =
          (op (algebraMap R B.A r) • (show (indSqzMod C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).M from (q, 0)),
           op (algebraMap R B.A r) • (0 : (twistExtMod C.idem_deg0 C.idem_d C.idem_self F_C incl QC).M))
        rw [op_algebraMap_smul Q r q,
          op_algebraMap_smul (indSqzMod _ _ _ _ _ _ _ _ _ _ _ QC) r (q, 0),
          smul_zero]
        exact Prod.ext (Prod.ext rfl (smul_zero r).symm) rfl
      map_grading := fun p q hq ↦ ⟨⟨hq, Submodule.zero_mem _⟩, Submodule.zero_mem _⟩
      map_d := LinearMap.ext fun q ↦ Prod.ext
        (by
          change (Q.d q, 0) = ((indSqzMod _ _ _ _ _ _ _ _ _ _ _ QC).d (q, 0)) + αQ.toFun 0
          rw [map_zero, add_zero]
          exact LinearMap.congr_fun
            (indSqzUnit C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib QC).map_d q)
        (by change (0 : _) = -((twistExtMod _ _ _ _ _ QC).d 0); rw [map_zero, neg_zero]) }
  have hσ_q : σ ≫ (restrictScalarsFunctor (baseHom B)).map qQ = 𝟙 _ :=
    DifferentialGradedModule.Hom.ext (LinearMap.ext fun q ↦
      indSqzLiftLin_zero C.idem_deg0 C.idem_d C.idem_self F_C hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
        (DifferentialGradedModule.Hom.toFun (𝟙 QC)) q)
  haveI : IsIso ((toDerivedCategory' (groundDGA R)).map ((restrictScalarsFunctor (baseHom B)).map qQ)) :=
    isIso_Q_restrictScalars (baseHom B) qQ hqQ_qi
  haveI : IsIso ((toDerivedCategory' (groundDGA R)).map σ) := by
    have h : (toDerivedCategory' (groundDGA R)).map σ ≫
        (toDerivedCategory' (groundDGA R)).map ((restrictScalarsFunctor (baseHom B)).map qQ) = 𝟙 _ := by
      rw [← Functor.map_comp, hσ_q, CategoryTheory.Functor.map_id]
    exact IsIso.of_isIso_fac_right h
  have hσ_Φ_qi : IsIso ((toDerivedCategory' (groundDGA R)).map
      (σ ≫ (restrictScalarsFunctor (baseHom B)).map Φ)) := by
    have huR : IsIso ((toDerivedCategory' (groundDGA R)).map
        ((restrictScalarsFunctor (baseHom C.toDGA)).map u)) :=
      isIso_Q_restrictScalars (baseHom C.toDGA) u hu_qi
    let e1 : restrictScalars (baseHom B) Q ≅ restrictScalars (baseHom C.toDGA) QC :=
      dgModIsoOfEquiv
        { toFun := LinearMap.id
          map_smul := fun (q : Q.M) r ↦ by
            change op (algebraMap R B.A (show R from r)) • q =
              op (incl.toAlgebraHom (algebraMap R C.toDGA.A (show R from r))) • q
            rw [incl.toAlgebraHom.commutes]
          map_grading := fun _ _ hq ↦ hq, map_d := rfl }
        LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
    let e2 : restrictScalars (baseHom C.toDGA) YtC ≅ restrictScalars (baseHom B) ZB :=
      dgModIsoOfEquiv
        { toFun := LinearMap.id
          map_smul := fun (y : Yt.M) r ↦ by
            change op (φ.toAlgebraHom (algebraMap R C.toDGA.A (show R from r))) • y =
              (ρ (ψ.toAlgebraHom (algebraMap R B.A (show R from r)))).unop y
            rw [φ.toAlgebraHom.commutes, ψ.toAlgebraHom.commutes, ρ.commutes]
            exact op_algebraMap_smul Yt (show R from r) y
          map_grading := fun _ _ hy ↦ hy, map_d := rfl }
        LinearMap.id (fun _ ↦ rfl) (fun _ ↦ rfl)
    have heq : σ ≫ (restrictScalarsFunctor (baseHom B)).map Φ =
        e1.hom ≫ (restrictScalarsFunctor (baseHom C.toDGA)).map u ≫ e2.hom :=
      DifferentialGradedModule.Hom.ext (LinearMap.ext fun q ↦ by
        change uBar.toFun (q, 0) - Hlin 0 = u.toFun q
        rw [map_zero, sub_zero]
        exact indSqzLiftLin_zero _ _ _ _ _ _ _ _ _ _ _ uZ.toFun q)
    rw [heq, Functor.map_comp, Functor.map_comp]; infer_instance
  have hΦR : IsIso ((toDerivedCategory' (groundDGA R)).map ((restrictScalarsFunctor (baseHom B)).map Φ)) := by
    rw [Functor.map_comp] at hσ_Φ_qi
    exact IsIso.of_isIso_comp_left ((toDerivedCategory' (groundDGA R)).map σ) _
  haveI : IsIso ((toDerivedCategory' B).map Φ) :=
    isIso_Q_of_map_restrictScalars (baseHom B) Φ hΦR
  exact ⟨(toDerivedCategory' T).obj Z,
    ⟨derivedRestrictionObjIso ψ Z ≪≫ (asIso ((toDerivedCategory' B).map Φ)).symm ≪≫
      asIso ((toDerivedCategory' B).map qQ) ≪≫ eQ⟩⟩

/-- **Main theorem**: `sqzToFreeExt` preserves `CompactLocalization` whenever `S` is homotopically
projective over the ground ring `R`. -/
theorem sqzToFreeExt_compactLocalization (C : FiniteDirectedDGA R)
    {S : DifferentialGradedAlgebra.{0, 0} R} {β : Type}
    (BS : GradedVertexBasis S C.numVertices β)
    (hS_kproj : kProj (groundDGA R) (restrictScalars (baseHom S) (regularModule S)))
    (φ : C.toDGA.Hom S) (hφ_idem : ∀ v, φ.toAlgebraHom (C.idem v) = BS.idem v)
    (hφ : CompactLocalization φ)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (F_C : FreeExtData C.toDGA C.idem ι)
    (wt : ι → ℕ) (hwt : ∀ j i, F_C.K.δ j i ≠ 0 → wt j < wt i)
    (hsq : ∀ i j (c : C.toDGA.A), C.idem (F_C.vR i) * c * C.idem (F_C.vL j) = 0)
    (d : SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)) →ₗ[R]
      SquareZeroExtCarrier C.toDGA (bimOf (TwistCol.module F_C.K)))
    (hd_fst : ∀ x, (d x).fst =
      C.toDGA.d x.fst + ∑ i, envAct C.toDGA (F_C.K.deg i + 1) (F_C.ω i) (TwistCol.ent F_C.K x.snd i))
    (hd_snd : ∀ x, (d x).snd = (bimOf (TwistCol.module F_C.K)).rightModule.d x.snd)
    (hd_sq : d.comp d = 0)
    (hd_mem : ∀ m x, x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      d x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) (m + 1))
    (hd_leib : ∀ m p x y,
      x ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) m →
      y ∈ SquareZeroExtCarrier.grading C.toDGA (bimOf (TwistCol.module F_C.K)) p →
      d (x * y) = d x * y + (m.negOnePow : ℤ) • (x * d y)) :
    CompactLocalization (sqzToFreeExt F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib) := by
  let B := twistedSqzDGA F_C d hd_sq hd_mem hd_leib
  let incl := twistedSqzIncl F_C d hd_fst hd_snd hd_sq hd_mem hd_leib
  let F_S := F_C.push φ hφ_idem
  let ιS := freeExtIncl BS F_S
  let ψ : B.Hom (freeExtDGA BS F_S) :=
    sqzToFreeExt F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib
  have hcomm : ψ.comp incl = ιS.comp φ := dgaHom_ext fun c ↦
    sqzToFreeExt_incl F_C BS φ hφ_idem hsq d hd_fst hd_snd hd_sq hd_mem hd_leib c
  refine ⟨sqzToFreeExt_isHomologicalEpi C BS hS_kproj φ hφ_idem hφ.epi F_C wt hwt hsq d
    hd_fst hd_snd hd_sq hd_mem hd_leib, ?_⟩
  obtain ⟨ι₀, U₀, hU₀_c, hU₀_loc⟩ := hφ.family
  refine ⟨ι₀, fun k ↦ (derivedTensorFunctor (Bimodule.regular incl)).obj (U₀ k),
    fun k ↦ isCompactObject_of_leftAdjoint (derivedTensorFunctor_adj_derivedRestriction incl)
      (preservesColimitsOfShape_derivedRestriction incl) (hU₀_c k), fun Y ↦ ?_⟩
  constructor
  · intro hY
    have hYC_loc : ∀ k, ShiftOrthogonal (U₀ k) ((derivedRestriction incl).obj Y) := fun k ↦
      (shiftOrthogonal_adj (derivedTensorFunctor_adj_derivedRestriction incl) (U₀ k) Y).mpr (hY k)
    exact exists_derivedRestriction_sqzToFreeExt_iso_of_restrict C BS hS_kproj φ hφ_idem
      F_C wt hwt hsq d hd_fst hd_snd hd_sq hd_mem hd_leib Y ((hU₀_loc _).mp hYC_loc)
  · rintro ⟨Z, ⟨eZ⟩⟩ k
    rw [← shiftOrthogonal_adj (derivedTensorFunctor_adj_derivedRestriction incl) (U₀ k) Y]
    exact ((hU₀_loc _).mpr ⟨(derivedRestriction ιS).obj Z, ⟨
      (derivedRestrictionComp φ ιS).app Z ≪≫
        eqToIso (by rw [← hcomm]) ≪≫
        (derivedRestrictionComp incl ψ).symm.app Z ≪≫
        (derivedRestriction incl).mapIso eZ⟩⟩) k
end CompactLoc

end IntegralARC.Kernel
