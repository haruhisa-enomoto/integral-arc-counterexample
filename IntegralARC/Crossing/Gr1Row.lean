/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Gr1Free
public import IntegralARC.Crossing.DiagLiftsQI

/-! # The length-one graded map of a free twisted extension

Let `ρ : freeExtDGA BV FV → TwistEnd.dga (push incl T)` be a length-preserving map extending
`ρ₀ : S_V → TwistEnd.dga T`, where `FV` and `FU` are pushforwards of one `FreeExtData FC`.
The length-one parts of the images of the generators form a `P1TwistLift`, and the map induced by
`ρ` on words of length one is a quasi-isomorphism if the map `twistColLiftMap` of this lift and the
pushforward along `envMap ρ₀` are.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule MulOpposite IntegralARC.Lift IntegralARC.Kernel
  IntegralARC.Lift.FiniteDirectedDGA IntegralARC.Kernel.Env TauCeti
open scoped TensorProduct DirectSum BigOperators

variable {R : Type} [CommRing R]

section LinQI

variable {A B C : DifferentialGradedAlgebra.{0, 0} R}

/-- Quasi-isomorphisms of underlying complexes of DG modules over different algebras. -/
def LinQI (M : DifferentialGradedModule.{0, 0, 0} A) (N : DifferentialGradedModule.{0, 0, 0} B)
    (g : M.M →ₗ[R] N.M) : Prop :=
  (∀ (m : ℤ) (y : N.M), y ∈ N.grading m → N.d y = 0 →
    ∃ (x : M.M) (h : N.M), x ∈ M.grading m ∧ M.d x = 0 ∧
      h ∈ N.grading (m - 1) ∧ N.d h = g x - y) ∧
  (∀ (m : ℤ) (x : M.M), x ∈ M.grading (m + 1) → M.d x = 0 →
    (∃ y : N.M, y ∈ N.grading m ∧ N.d y = g x) → ∃ u : M.M, u ∈ M.grading m ∧ M.d u = x)

variable {M : DifferentialGradedModule.{0, 0, 0} A} {N : DifferentialGradedModule.{0, 0, 0} B}
  {P : DifferentialGradedModule.{0, 0, 0} C}

lemma LinQI.comp {f : M.M →ₗ[R] N.M} {g : N.M →ₗ[R] P.M} (hf : LinQI M N f) (hg : LinQI N P g)
    (hfm : ∀ m x, x ∈ M.grading m → f x ∈ N.grading m) (hfd : ∀ x, N.d (f x) = f (M.d x))
    (hgm : ∀ m x, x ∈ N.grading m → g x ∈ P.grading m) (hgd : ∀ x, P.d (g x) = g (N.d x)) :
    LinQI M P (g.comp f) := by
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · obtain ⟨x, h, hx, hdx, hh, hdh⟩ := hg.1 m y hy hdy
    obtain ⟨x', h', hx', hdx', hh', hdh'⟩ := hf.1 m x hx hdx
    refine ⟨x', g h' + h, hx', hdx', add_mem (hgm _ _ hh') hh, ?_⟩
    rw [map_add, hgd, hdh', hdh, map_sub, LinearMap.comp_apply]; abel
  · obtain ⟨u, hu, hdu⟩ := hg.2 m (f x) (hfm _ _ hx) (by rw [hfd, hdx, map_zero]) ⟨y, hy, hdy⟩
    exact hf.2 m x hx hdx ⟨u, hu, hdu⟩

lemma LinQI.of_bij {f : M.M →ₗ[R] N.M} (hinj : ∀ m x, x ∈ M.grading m → f x = 0 → x = 0)
    (hfd : ∀ x, N.d (f x) = f (M.d x))
    (hsurj : ∀ m y, y ∈ N.grading m → ∃ x ∈ M.grading m, f x = y) : LinQI M N f := by
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx ⟨y, hy, hdy⟩ ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hsurj m y hy
    refine ⟨x, 0, hx, hinj _ _ (M.d_mem _ _ hx) ?_, Submodule.zero_mem _, by rw [map_zero, sub_self]⟩
    rw [← hfd, hdy]
  · obtain ⟨u, hu, rfl⟩ := hsurj m y hy
    exact ⟨u, hu, sub_eq_zero.mp (hinj _ _ (sub_mem (M.d_mem _ _ hu) hx)
      (by rw [map_sub, ← hfd, hdy, sub_self]))⟩

/-- If `g ∘ f` is a quasi-isomorphism and `f` is bijective, then `g` is a quasi-isomorphism. -/
lemma LinQI.of_comp {f : M.M →ₗ[R] N.M} {g : N.M →ₗ[R] P.M} (hgf : LinQI M P (g.comp f))
    (hinj : Function.Injective f) (hfm : ∀ m x, x ∈ M.grading m → f x ∈ N.grading m)
    (hfd : ∀ x, N.d (f x) = f (M.d x))
    (hsurj : ∀ m y, y ∈ N.grading m → ∃ x ∈ M.grading m, f x = y) : LinQI N P g := by
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx hy ↦ ?_⟩
  · obtain ⟨x, h, hx, hdx, hh, hdh⟩ := hgf.1 m y hy hdy
    exact ⟨f x, h, hfm _ _ hx, by rw [hfd, hdx, map_zero], hh, hdh⟩
  · obtain ⟨u, hu, rfl⟩ := hsurj _ x hx
    obtain ⟨v, hv, hdv⟩ := hgf.2 m u hu (hinj (by rw [← hfd, hdx, map_zero])) hy
    exact ⟨f v, hfm _ _ hv, by rw [hfd, hdv]⟩

lemma LinQI.congr {f g : M.M →ₗ[R] N.M} (hf : LinQI M N f)
    (h : ∀ m x, x ∈ M.grading m → f x = g x) : LinQI M N g := by
  refine ⟨fun m y hy hdy ↦ ?_, fun m x hx hdx hy ↦ ?_⟩
  · obtain ⟨x, k, hx, hdx, hk, hdk⟩ := hf.1 m y hy hdy
    exact ⟨x, k, hx, hdx, hk, by rw [← h m x hx, hdk]⟩
  · exact hf.2 m x hx hdx (by rwa [h _ x hx])

end LinQI

section Proj

variable {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
  [Fintype ι] [DecidableEq ι] (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι)

lemma proj1_mul_incl (y : (freeExtDGA BS F).A) (a : S.A) :
    proj1 BS F (y * (freeExtIncl BS F).toAlgebraHom a) =
      proj1 BS F y * (freeExtIncl BS F).toAlgebraHom a :=
  wtProj_mul_ofS (fun _ ↦ 0) 1 y a

lemma proj1_incl_mul (a : S.A) (y : (freeExtDGA BS F).A) :
    proj1 BS F ((freeExtIncl BS F).toAlgebraHom a * y) =
      (freeExtIncl BS F).toAlgebraHom a * proj1 BS F y := by
  let l := LinearMap.mulLeft R ((freeExtIncl BS F).toAlgebraHom a)
  have hl : ∀ z, l z = freeExtMulLeftS BS F a z := fun z ↦ freeExtOfS_mul_eq BS F a z
  refine LinearMap.congr_fun (f := (proj1 BS F).comp l) (g := l.comp (proj1 BS F))
    (extD_ext BS F fun w ↦ ?_) y
  rw [LinearMap.comp_apply, LinearMap.comp_apply, proj1_word, hl]
  have hs : ∀ P : ℕ → Prop, P (extIdxLen w) →
      ∀ z ∈ (freeExtMulLeftS BS F a (freeExtOfWord BS F w)).support, P (extIdxLen z) := fun P hP ↦
    support_freeExtMulLeftS_weight (wt := fun _ ↦ 0) a fun z hz ↦ by
      rw [support_ofWord_eq w z hz]; exact hP
  split_ifs with hw
  · rw [hl]; exact wtProj_eq_self (hs (· = 1) hw)
  · rw [map_zero]; exact wtProj_eq_zero (hs (· ≠ 1) hw)

/-- Elements of length at most one split into a length-one part and an element of `S`. -/
lemma exists_len_le_one {y : (freeExtDGA BS F).A}
    (hy : ∀ w ∈ (show ExtCarrier BS F from y).support, extIdxLen w ≤ 1) :
    ∃ a : S.A, y = proj1 BS F y + (freeExtIncl BS F).toAlgebraHom a := by
  let y' : ExtCarrier BS F := y
  have hword : ∀ w : ExtIdx BS F, extIdxLen w ≤ 1 →
      ∃ a : S.A, wordD BS F w = proj1 BS F (wordD BS F w) + (freeExtIncl BS F).toAlgebraHom a := by
    rintro ⟨u, v, w⟩ hw
    cases w with
    | base b =>
      refine ⟨BS.basis b, ?_⟩
      rw [proj1_word, if_neg (by change ¬(0 = 1); omega), zero_add]
      exact (freeExtOfS_basis b).symm
    | cons b i hb rest =>
      refine ⟨0, ?_⟩
      rw [proj1_word, if_pos, map_zero, add_zero]
      change 0 + 1 + rest.weight (fun _ ↦ 0) ≤ 1 at hw
      change 0 + 1 + rest.weight (fun _ ↦ 0) = 1
      omega
  choose! a ha using hword
  have hsum : y = ∑ w ∈ y'.support, y' w • wordD BS F w :=
    (Finsupp.sum_single y').symm.trans (Finset.sum_congr rfl fun w _ ↦ (Finsupp.smul_single_one w (y' w)).symm)
  refine ⟨∑ w ∈ y'.support, y' w • a w, ?_⟩
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  rw [map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  rw [map_smul, map_smul, ← smul_add, ← ha w (hy w hw)]

lemma proj1_d_proj1 {y : (freeExtDGA BS F).A}
    (hy : ∀ w ∈ (show ExtCarrier BS F from y).support, extIdxLen w ≤ 1) :
    proj1 BS F ((freeExtDGA BS F).d (proj1 BS F y)) = proj1 BS F ((freeExtDGA BS F).d y) := by
  obtain ⟨a, ha⟩ := exists_len_le_one BS F hy
  conv_rhs => rw [ha]
  rw [map_add, map_add, ← (freeExtIncl BS F).map_d, proj1_incl, add_zero]

end Proj

section Row

variable {SV SU : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {βU ι : Type}
  [Fintype ι] [DecidableEq ι] (BU : GradedVertexBasis SU n βU) (F : FreeExtData SU BU.idem ι)
  {α : Type} [Fintype α] [DecidableEq α] (T : TwistCol.Data SU α) (ρ₀ : SV.Hom (TwistEnd.dga T))

/-- The `(j, l)` entry of a row of columns. -/
def gr1Ent (y : (twistRowMod T ρ₀ (extColMod BU F T 1)).M) (j l : α) : (freeExtDGA BU F).A :=
  (y.1 l).1 j

variable {BU F T ρ₀}

lemma gr1Ent_ext {y z : (twistRowMod T ρ₀ (extColMod BU F T 1)).M}
    (h : ∀ j l, gr1Ent BU F T ρ₀ y j l = gr1Ent BU F T ρ₀ z j l) : y = z :=
  Subtype.ext (funext fun l ↦ Subtype.ext (funext fun j ↦ h j l))

lemma gr1Ent_mem {m : ℤ} {y : (twistRowMod T ρ₀ (extColMod BU F T 1)).M}
    (hy : y ∈ (twistRowMod T ρ₀ (extColMod BU F T 1)).grading m) (j l : α) :
    gr1Ent BU F T ρ₀ y j l ∈ (freeExtDGA BU F).grading (m + T.deg l - T.deg j) :=
  hy l j

lemma gr1Ent_proj1 (y : (twistRowMod T ρ₀ (extColMod BU F T 1)).M) (j l : α) :
    proj1 BU F (gr1Ent BU F T ρ₀ y j l) = gr1Ent BU F T ρ₀ y j l :=
  wtProj_eq_self ((y.1 l).2.1 j)

lemma gr1Ent_left (y : (twistRowMod T ρ₀ (extColMod BU F T 1)).M) (j l : α) :
    (freeExtIncl BU F).toAlgebraHom (T.f j) * gr1Ent BU F T ρ₀ y j l = gr1Ent BU F T ρ₀ y j l :=
  (freeExtOfS_mul_eq _ _ _ _).trans ((y.1 l).2.2 j)

lemma gr1Ent_right (y : (twistRowMod T ρ₀ (extColMod BU F T 1)).M) (j l : α) :
    gr1Ent BU F T ρ₀ y j l * (freeExtIncl BU F).toAlgebraHom (T.f l) = gr1Ent BU F T ρ₀ y j l :=
  congrFun (congrArg Subtype.val (y.2 l)) j

variable (BU F T ρ₀)

/-- The row of columns of a twisted bimodule over `F.K`. -/
def gr1Row (m : ℤ) : TwistBim T (TwistCol.module F.K) m →ₗ[R]
    (twistRowMod T ρ₀ (extColMod BU F T 1)).M where
  toFun X := ⟨fun l ↦ ⟨fun j ↦ genLin BU F (X.val j l),
      fun j ↦ by
        have h := support_wtProj (fun _ ↦ 0) 1 (genLin BU F (X.val j l))
        rw [show wtProj (fun _ ↦ 0) 1 (genLin BU F (X.val j l)) = genLin BU F (X.val j l) from
          proj1_genLin BU F _] at h
        exact h,
      fun j ↦ by
        refine (freeExtOfS_mul_eq BU F _ _).symm.trans ?_
        have h := genLin_bimLMul BU F (T.f_mem j) (X.mem j l)
        rw [X.cut_left] at h
        exact h.symm⟩,
    fun l ↦ Subtype.ext (funext fun j ↦ by
      have h := genLin_bimRMul BU F (T.f l) (X.mem j l)
      rw [X.cut_right] at h
      exact h.symm)⟩
  map_add' X Y := gr1Ent_ext fun j l ↦ map_add (genLin BU F) (X.val j l) (Y.val j l)
  map_smul' c X := gr1Ent_ext fun j l ↦ map_smul (genLin BU F) c (X.val j l)

lemma gr1Ent_row {m : ℤ} (X : TwistBim T (TwistCol.module F.K) m) (j l : α) :
    gr1Ent BU F T ρ₀ (gr1Row BU F T ρ₀ m X) j l = genLin BU F (X.val j l) := rfl

lemma gr1Ent_d {m : ℤ} {y : (twistRowMod T ρ₀ (extColMod BU F T 1)).M}
    (hy : y ∈ (twistRowMod T ρ₀ (extColMod BU F T 1)).grading m) (j l : α) :
    gr1Ent BU F T ρ₀ ((twistRowMod T ρ₀ (extColMod BU F T 1)).d y) j l =
      ∑ k, (freeExtIncl BU F).toAlgebraHom (T.δ j k) * gr1Ent BU F T ρ₀ y k l +
        TwistCol.sgn T j • proj1 BU F ((freeExtDGA BU F).d (gr1Ent BU F T ρ₀ y j l)) -
        (m.negOnePow : ℤ) • ∑ k, gr1Ent BU F T ρ₀ y j k * (freeExtIncl BU F).toAlgebraHom (T.δ k l) := by
  let N := extColMod BU F T 1
  let ev : N.M →ₗ[R] (freeExtDGA BU F).A :=
    { toFun := fun z ↦ z.1 j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have h0 : ((twistRowMod T ρ₀ N).d y).1 l = N.d (y.1 l) -
      ∑ k, ((T.deg k).negOnePow : ℤ) • (op (T.δ k l) • fdParity N (y.1 k)) := rfl
  have h1 : ∀ k, ((T.deg k).negOnePow : ℤ) • (op (T.δ k l) • fdParity N (y.1 k)) =
      (m.negOnePow : ℤ) • (op (T.δ k l) • y.1 k) := fun k ↦ by
    rw [fdParity_of_mem N (hy k), smul_comm (op (T.δ k l)), smul_smul]
    congr 1
    rw [← Units.val_mul, ← Int.negOnePow_add]
    exact gm_sign ⟨T.deg k, by ring⟩
  have h2 : ev (N.d (y.1 l)) = ∑ k, (freeExtIncl BU F).toAlgebraHom (T.δ j k) * gr1Ent BU F T ρ₀ y k l +
      TwistCol.sgn T j • proj1 BU F ((freeExtDGA BU F).d (gr1Ent BU F T ρ₀ y j l)) :=
    congrArg (· + _) (Finset.sum_congr rfl fun k _ ↦ (freeExtOfS_mul_eq BU F _ _).symm)
  change ev (((twistRowMod T ρ₀ N).d y).1 l) = _
  rw [h0, map_sub, h2, map_sum, Finset.smul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [h1, map_zsmul]
  rfl

lemma gr1Row_d {m : ℤ} (X : TwistBim T (TwistCol.module F.K) m) :
    (twistRowMod T ρ₀ (extColMod BU F T 1)).d (gr1Row BU F T ρ₀ m X) =
      gr1Row BU F T ρ₀ (m + 1) (TwistBim.d X) := by
  have hm : gr1Row BU F T ρ₀ m X ∈ (twistRowMod T ρ₀ (extColMod BU F T 1)).grading m :=
    fun l j ↦ genLin_mem BU F (X.mem j l)
  refine gr1Ent_ext fun j l ↦ ?_
  rw [gr1Ent_d BU F T ρ₀ hm]
  simp only [gr1Ent_row]
  rw [proj1_d_genLin]
  change _ = genLin BU F (∑ i, bimLMul _ (m + T.deg l - T.deg i) (T.δ j i) (X.val i l)
    + TwistCol.sgn T j • (TwistCol.module F.K).d (X.val j l)
    - (m.negOnePow : ℤ) • ∑ i, bimRMul _ (X.val j i) (T.δ i l))
  rw [map_sub, map_add, map_zsmul, map_zsmul, map_sum, map_sum]
  simp only [genLin_bimLMul BU F (T.δ_mem _ _) (X.mem _ _), genLin_bimRMul BU F _ (X.mem _ _)]

/-- The map from the DG module of twisted bimodules to rows of columns. -/
def gr1RowLin : (twistBimDGM T (TwistCol.module F.K)).M →ₗ[R]
    (twistRowMod T ρ₀ (extColMod BU F T 1)).M :=
  DirectSum.toModule R ℤ _ (gr1Row BU F T ρ₀)

lemma gr1RowLin_of {m : ℤ} (X : TwistBim T (TwistCol.module F.K) m) :
    gr1RowLin BU F T ρ₀ (DirectSum.of (TwistBim T (TwistCol.module F.K)) m X) =
      gr1Row BU F T ρ₀ m X :=
  DirectSum.toModule_lof R m X

lemma gr1RowLin_mem (m : ℤ) (x : (twistBimDGM T (TwistCol.module F.K)).M)
    (hx : x ∈ (twistBimDGM T (TwistCol.module F.K)).grading m) :
    gr1RowLin BU F T ρ₀ x ∈ (twistRowMod T ρ₀ (extColMod BU F T 1)).grading m := by
  obtain ⟨X, rfl⟩ := hx
  refine (congrArg (· ∈ (twistRowMod T ρ₀ (extColMod BU F T 1)).grading m)
    (gr1RowLin_of BU F T ρ₀ X)).mpr ?_
  exact fun l j ↦ genLin_mem BU F (X.mem j l)

lemma gr1RowLin_d (x : (twistBimDGM T (TwistCol.module F.K)).M) :
    (twistRowMod T ρ₀ (extColMod BU F T 1)).d (gr1RowLin BU F T ρ₀ x) =
      gr1RowLin BU F T ρ₀ ((twistBimDGM T (TwistCol.module F.K)).d x) := by
  induction x using DirectSum.Decomposition.inductionOn (twistBimDGM T (TwistCol.module F.K)).grading with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | @homogeneous m x =>
    obtain ⟨x, X, rfl⟩ := x
    refine (congrArg _ (gr1RowLin_of BU F T ρ₀ X)).trans ((gr1Row_d BU F T ρ₀ X).trans ?_)
    refine (gr1RowLin_of BU F T ρ₀ (TwistBim.d X)).symm.trans (congrArg _ ?_)
    exact (twistBimDGM_of_d T _ X).symm

/-- A matrix of length-one entries as a twisted bimodule. -/
def twOfMat {m : ℤ} (N : α → α → (freeExtDGA BU F).A)
    (hN : ∀ j l, N j l ∈ (freeExtDGA BU F).grading (m + T.deg l - T.deg j))
    (hL : ∀ j l, (freeExtIncl BU F).toAlgebraHom (T.f j) * N j l = N j l)
    (hR : ∀ j l, N j l * (freeExtIncl BU F).toAlgebraHom (T.f l) = N j l) :
    TwistBim T (TwistCol.module F.K) m where
  val j l := genInv BU F (N j l)
  mem j l := genInv_mem BU F (hN j l)
  cut j l := by
    have hm := genInv_mem BU F (hN j l)
    refine genLin_injective BU F ?_
    rw [pt_deg0_smul_eq _ (m + T.deg l - T.deg j) (T.f_mem j),
      genLin_bimRMul BU F _ (bimLMul_mem _ (T.f_mem j) hm), genLin_bimLMul BU F (T.f_mem j) hm,
      genLin_genInv, ← proj1_incl_mul, ← proj1_mul_incl, hL, hR]

lemma genLin_twOfMat {m : ℤ} (N : α → α → (freeExtDGA BU F).A) (hN hL hR) (j l : α) :
    genLin BU F ((twOfMat BU F T (m := m) N hN hL hR).val j l) = proj1 BU F (N j l) :=
  genLin_genInv BU F _

lemma gr1RowLin_qi : LinQI (twistBimDGM T (TwistCol.module F.K))
    (twistRowMod T ρ₀ (extColMod BU F T 1)) (gr1RowLin BU F T ρ₀) := by
  refine LinQI.of_bij ?_ (gr1RowLin_d BU F T ρ₀) fun m y hy ↦ ?_
  · rintro m _ ⟨X, rfl⟩ h
    have h' : gr1Row BU F T ρ₀ m X = 0 := (gr1RowLin_of BU F T ρ₀ X).symm.trans h
    have hX : X = 0 := TwistBim.ext fun j l ↦ genLin_injective BU F
      ((congrArg (fun y ↦ gr1Ent BU F T ρ₀ y j l) h').trans (map_zero _).symm)
    exact (congrArg _ hX).trans (map_zero _)
  · let X := twOfMat BU F T (m := m) (gr1Ent BU F T ρ₀ y) (gr1Ent_mem hy) (gr1Ent_left y) (gr1Ent_right y)
    refine ⟨DirectSum.of (TwistBim T (TwistCol.module F.K)) m X, ⟨X, rfl⟩,
      (gr1RowLin_of BU F T ρ₀ X).trans (gr1Ent_ext fun j l ↦ ?_)⟩
    exact (genLin_genInv BU F _).trans (gr1Ent_proj1 y j l)

end Row

section Lift

variable {C SV SU : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {βV βU ι : Type}
  [Fintype ι] [DecidableEq ι] {idemC : Fin n → C.A}
  (BV : GradedVertexBasis SV n βV) (BU : GradedVertexBasis SU n βU)
  (χV : C.Hom SV) (hV : ∀ v, χV.toAlgebraHom (idemC v) = BV.idem v)
  (χU : C.Hom SU) (hU : ∀ v, χU.toAlgebraHom (idemC v) = BU.idem v)
  (FC : FreeExtData C idemC ι) {α : Type} [Fintype α] [DecidableEq α]
  (T : TwistCol.Data SU α) (ρ₀ : SV.Hom (TwistEnd.dga T))
  (ρ : (freeExtDGA BV (FC.push χV hV)).Hom
    (TwistEnd.dga (TwistCol.push (freeExtIncl BU (FC.push χU hU)) T)))
  (hbase : ∀ (s : SV.A) (j i : α),
    TwistEnd.val (TwistCol.push (freeExtIncl BU (FC.push χU hU)) T)
      (ρ.toAlgebraHom (freeExtOfS BV (FC.push χV hV) s)) j i =
      freeExtOfS BU (FC.push χU hU) (TwistEnd.val T (ρ₀.toAlgebraHom s) j i))
  (hlen : ∀ {r : ℕ} {x : (freeExtDGA BV (FC.push χV hV)).A}, (∀ w ∈ x.support, extIdxLen w ≤ r) →
    ∀ j i, ∀ w ∈ (TwistEnd.val (TwistCol.push (freeExtIncl BU (FC.push χU hU)) T)
      (ρ.toAlgebraHom x) j i).support, extIdxLen w ≤ r)

/-- The entry map of matrices over the extension. -/
def tval (j l : α) : (TwistEnd.dga (TwistCol.push (freeExtIncl BU (FC.push χU hU)) T)).A →ₗ[R]
    (freeExtDGA BU (FC.push χU hU)).A where
  toFun N := TwistEnd.val _ N j l
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tval_mul (M N : (TwistEnd.dga (TwistCol.push (freeExtIncl BU (FC.push χU hU)) T)).A) (j l : α) :
    tval BU χU hU FC T j l (M * N) = ∑ k, tval BU χU hU FC T j k M * tval BU χU hU FC T k l N := rfl

variable {ρ₀ ρ}

include hbase in
lemma tval_base (s : SV.A) (j l : α) :
    tval BU χU hU FC T j l (ρ.toAlgebraHom ((freeExtIncl BV (FC.push χV hV)).toAlgebraHom s)) =
      (freeExtIncl BU (FC.push χU hU)).toAlgebraHom (TwistEnd.val T (ρ₀.toAlgebraHom s) j l) :=
  hbase s j l

include hbase in
/-- The signed two-sided action is compatible with the identification of length-one words. -/
lemma genLin_envActEntry {m : ℤ} (X : TwistBim T (TwistCol.module (FC.push χU hU).K) m)
    (N : (TwistEnd.dga (TwistCol.push (freeExtIncl BU (FC.push χU hU)) T)).A)
    (hXN : ∀ j l, genLin BU (FC.push χU hU) (X.val j l) =
      proj1 BU (FC.push χU hU) (tval BU χU hU FC T j l N)) (j l : α) (u : (E SV).A) :
    genLin BU (FC.push χU hU) (TwistBim.envActEntry T _ X j l ((envMap ρ₀).toAlgebraHom u)) =
      proj1 BU (FC.push χU hU) (tval BU χU hU FC T j l (envAct _ m N ((envMap ρ).toAlgebraHom
        ((envMap (freeExtIncl BV (FC.push χV hV))).toAlgebraHom u)))) := by
  induction u using Env.induction_pt SV with
  | h0 => simp only [map_zero]
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hpt p q r s hr hs =>
    have htw : tw SV m r ∈ SV.grading p := by
      rw [tw_of_mem SV m hr]; exact zsmul_mem hr _
    rw [envMap_pt, envMap_pt, envMap_pt, TwistBim.envActEntry_pt, envAct_pt, ← env_tw_map, ← env_tw_map,
      ← env_tw_map, tval_mul, map_sum (proj1 _ _)]
    refine (map_sum (genLin _ _) _ _).trans ?_
    refine (Finset.sum_congr rfl fun a _ ↦ map_sum (genLin _ _) _ _).trans ?_
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
    rw [tval_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h1 := ρ₀.map_grading p _ htw j a
    refine (genLin_bimRMul BU _ _ (bimLMul_mem _ h1 (X.mem a b))).trans ?_
    refine (congrArg (· * _) (genLin_bimLMul BU _ h1 (X.mem a b))).trans ?_
    rw [hXN,
      tval_base BV BU χV hV χU hU FC T hbase, tval_base BV BU χV hV χU hU FC T hbase, proj1_mul_incl,
      proj1_incl_mul]

variable (ρ)

/-- The length-one part of the image of a generator. -/
def gr1Gen (i : ι) : TwistBim T (TwistCol.module (FC.push χU hU).K) (FC.K.deg i) :=
  twOfMat BU (FC.push χU hU) T
    (fun j l ↦ tval BU χU hU FC T j l (ρ.toAlgebraHom (freeExtGen BV (FC.push χV hV) i)))
    (fun j l ↦ ρ.map_grading _ _ (freeExtGen_mem BV (FC.push χV hV) i) j l)
    (fun j l ↦ ((ρ.toAlgebraHom (freeExtGen BV (FC.push χV hV) i)).cut j l).1)
    (fun j l ↦ ((ρ.toAlgebraHom (freeExtGen BV (FC.push χV hV) i)).cut j l).2)

lemma genLin_gr1Gen (i : ι) (j l : α) :
    genLin BU (FC.push χU hU) ((gr1Gen BV BU χV hV χU hU FC T ρ i).val j l) =
      proj1 BU (FC.push χU hU)
        (tval BU χU hU FC T j l (ρ.toAlgebraHom (freeExtGen BV (FC.push χV hV) i))) :=
  genLin_twOfMat BU _ T _ _ _ _ j l

variable (hC : ∀ v, idemC v ∈ C.grading 0)

include hlen in
lemma tval_len (i : ι) (j l : α) : ∀ w ∈ (show ExtCarrier BU (FC.push χU hU) from
    tval BU χU hU FC T j l (ρ.toAlgebraHom (freeExtGen BV (FC.push χV hV) i))).support,
      extIdxLen w ≤ 1 := by
  refine hlen (r := 1) (fun w hw ↦ ?_) j l
  have h : proj1 BV (FC.push χV hV) (freeExtGen BV (FC.push χV hV) i) =
      freeExtGen BV (FC.push χV hV) i := by
    have h1 := genLin_single BV (FC.push χV hV) i 1
    rw [map_one (envMap (freeExtIncl BV (FC.push χV hV))).toAlgebraHom, envAct_one] at h1
    rw [← h1, proj1_genLin]
  have hw' : w ∈ (lenProj BV (FC.push χV hV) 1 (freeExtGen BV (FC.push χV hV) i)).support := by
    rw [show lenProj BV (FC.push χV hV) 1 (freeExtGen BV (FC.push χV hV) i) =
      freeExtGen BV (FC.push χV hV) i from h]; exact hw
  exact (support_wtProj (fun _ ↦ 0) 1 _ w hw').le

/-- **The lift of `FC.K` given by the length-one parts of the images of the generators.** -/
def gr1Lift : P1TwistLift T (ρ₀.comp χV)
    (TwistCol.module (TwistCol.push (envMap χU) FC.K)) FC.K
    (fun i ↦ idemC (FC.vL i)) (fun i ↦ idemC (FC.vR i)) (fun i ↦ hC _) (fun i ↦ hC _) where
  κ i := gr1Gen BV BU χV hV χU hU FC T ρ i
  κ_left i := TwistBim.ext fun j l ↦ genLin_injective BU (FC.push χU hU) (by
    let X := gr1Gen BV BU χV hV χU hU FC T ρ i
    have h1 := (ρ₀.comp χV).map_grading 0 _ (hC (FC.vL i))
    change genLin BU (FC.push χU hU) (∑ k, bimLMul _ (FC.K.deg i + T.deg l - T.deg k)
      (TwistEnd.val T (ρ₀.toAlgebraHom (χV.toAlgebraHom (idemC (FC.vL i)))) j k) (X.val k l)) = _
    rw [map_sum, genLin_gr1Gen, ← freeExtGen_left BV (FC.push χV hV) i, map_mul, tval_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine (genLin_bimLMul BU _ (h1 j k) (X.mem k l)).trans ?_
    rw [genLin_gr1Gen,
      tval_base BV BU χV hV χU hU FC T hbase, proj1_incl_mul, ← hV]
    rfl)
  κ_right i := TwistBim.ext fun j l ↦ genLin_injective BU (FC.push χU hU) (by
    let X := gr1Gen BV BU χV hV χU hU FC T ρ i
    change genLin BU (FC.push χU hU) (∑ k, bimRMul _ (X.val j k)
      (TwistEnd.val T (ρ₀.toAlgebraHom (χV.toAlgebraHom (idemC (FC.vR i)))) k l)) = _
    rw [map_sum, genLin_gr1Gen, ← freeExtGen_right BV (FC.push χV hV) i, map_mul, tval_mul, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine (genLin_bimRMul BU _ _ (X.mem j k)).trans ?_
    rw [genLin_gr1Gen,
      tval_base BV BU χV hV χU hU FC T hbase, proj1_mul_incl, ← hV]
    rfl)
  κ_d i j l := genLin_injective BU (FC.push χU hU) (by
    let Tp := TwistCol.push (freeExtIncl BU (FC.push χU hU)) T
    let X := gr1Gen BV BU χV hV χU hU FC T ρ i
    let N := ρ.toAlgebraHom (freeExtGen BV (FC.push χV hV) i)
    have hN : N ∈ (TwistEnd.dga Tp).grading (FC.K.deg i) :=
      ρ.map_grading _ _ (freeExtGen_mem BV (FC.push χV hV) i)
    have hL : genLin BU (FC.push χU hU) ((TwistBim.d X).val j l) =
        proj1 BU (FC.push χU hU) (tval BU χU hU FC T j l ((TwistEnd.dga Tp).d N)) := by
      have h1 : tval BU χU hU FC T j l ((TwistEnd.dga Tp).d N) =
          ∑ k, (freeExtIncl BU (FC.push χU hU)).toAlgebraHom (T.δ j k) * tval BU χU hU FC T k l N +
          TwistCol.sgn T j • (freeExtDGA BU (FC.push χU hU)).d (tval BU χU hU FC T j l N) -
          ((FC.K.deg i).negOnePow : ℤ) • ∑ k, tval BU χU hU FC T j k N *
            (freeExtIncl BU (FC.push χU hU)).toAlgebraHom (T.δ k l) :=
        TwistEnd.val_dLin_homog Tp hN j l
      change genLin BU (FC.push χU hU) (∑ k, bimLMul _ (FC.K.deg i + T.deg l - T.deg k) (T.δ j k) (X.val k l)
        + TwistCol.sgn T j • (TwistCol.module _).d (X.val j l)
        - ((FC.K.deg i).negOnePow : ℤ) • ∑ k, bimRMul _ (X.val j k) (T.δ k l)) = _
      rw [h1, map_sub, map_sub, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_sum,
        map_sum, map_sum, map_sum]
      simp only [genLin_bimLMul BU _ (T.δ_mem _ _) (X.mem _ _), genLin_bimRMul BU _ _ (X.mem _ _),
        proj1_incl_mul, proj1_mul_incl]
      rw [← proj1_d_genLin]
      simp only [X, genLin_gr1Gen]
      rw [proj1_d_proj1 BU _ (tval_len BV BU χV hV χU hU FC T ρ hlen i j l)]
    refine hL.trans ?_
    have hd : (TwistEnd.dga Tp).d N = ρ.toAlgebraHom
        ((freeExtIncl BV (FC.push χV hV)).toAlgebraHom (χV.toAlgebraHom (FC.ω i))) +
        ∑ r, envAct _ (FC.K.deg r) (ρ.toAlgebraHom (freeExtGen BV (FC.push χV hV) r))
          ((envMap ρ).toAlgebraHom ((envMap (freeExtIncl BV (FC.push χV hV))).toAlgebraHom
            ((envMap χV).toAlgebraHom (FC.K.δ r i)))) := by
      have h := congrArg ρ.toAlgebraHom (freeExtGen_d BV (FC.push χV hV) i)
      rw [map_add, map_sum, ρ.map_d] at h
      refine h.trans (congrArg _ (Finset.sum_congr rfl fun r _ ↦ envAct_map _ _ _ _))
    rw [hd, map_add, map_add, tval_base BV BU χV hV χU hU FC T hbase, proj1_incl, zero_add, map_sum,
      map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun r _ ↦ ?_) (map_sum (genLin _ _) _ _).symm
    rw [dlp_envMap_comp]
    exact (genLin_envActEntry BV BU χV hV χU hU FC T hbase _ _
      (genLin_gr1Gen BV BU χV hV χU hU FC T ρ r) j l _).symm)

omit [DecidableEq ι] in
/-- The pushforward along a composite as a quasi-isomorphism on underlying complexes. -/
lemma exists_push_comp_qi {A₁ A₂ A₃ : DifferentialGradedAlgebra.{0, 0} R} [DecidableEq ι]
    (φ₁ : A₁.Hom A₂) (φ₂ : A₂.Hom A₃)
    (K : TwistCol.Data A₁ ι) (hqi : DGMQuasiIso (twistColPushMap φ₂ (TwistCol.push φ₁ K)))
    (σ : A₁.Hom A₃) (hσ : ∀ a, σ.toAlgebraHom a = φ₂.toAlgebraHom (φ₁.toAlgebraHom a)) :
    ∃ g : (TwistCol.module (TwistCol.push φ₁ K)).M →ₗ[R] (TwistCol.module (TwistCol.push σ K)).M,
      LinQI _ _ g ∧ (∀ m x, x ∈ (TwistCol.module (TwistCol.push φ₁ K)).grading m →
        g x ∈ (TwistCol.module (TwistCol.push σ K)).grading m) ∧
      (∀ x, (TwistCol.module (TwistCol.push σ K)).d (g x) =
        g ((TwistCol.module (TwistCol.push φ₁ K)).d x)) ∧
      ∀ x i, TwistCol.ent (TwistCol.push σ K) (g x) i =
        φ₂.toAlgebraHom (TwistCol.ent (TwistCol.push φ₁ K) x i) := by
  obtain rfl : σ = φ₂.comp φ₁ := by
    apply dgaHom_ext; exact hσ
  let g := twistColPushMap φ₂ (TwistCol.push φ₁ K)
  exact ⟨g.toFun, hqi, g.map_grading, fun x ↦ (LinearMap.congr_fun g.map_d x).symm, fun _ _ ↦ rfl⟩

/-- Evaluation at the generators as a map onto the words of length one. -/
def genOne {S : DifferentialGradedAlgebra.{0, 0} R} {n : ℕ} {β ι : Type}
    [Fintype ι] [DecidableEq ι] (BS : GradedVertexBasis S n β) (F : FreeExtData S BS.idem ι) :
    (TwistCol.module F.K).M →ₗ[R] (extGrMod BS F 1).M where
  toFun x := ⟨genLin BS F x, proj1_genLin BS F x⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- **The length-one graded map is a quasi-isomorphism** if the lift map of the length-one parts of
the images of the generators and the pushforward along `envMap ρ₀` are. -/
theorem freeExtTwistGr1_qi
    (hL : DGMQuasiIso (twistColLiftMap (gr1Lift BV BU χV hV χU hU FC T ρ hbase hlen hC) FC.f_eq))
    (hpush : DGMQuasiIso (twistColPushMap (envMap ρ₀) (FC.push χV hV).K)) :
    DGMQuasiIso (freeExtTwistGrMap BV (FC.push χV hV) BU (FC.push χU hU) T ρ₀ ρ hbase hlen 1) := by
  let FV := FC.push χV hV
  let FU := FC.push χU hU
  let L := gr1Lift BV BU χV hV χU hU FC T ρ hbase hlen hC
  let Φ := twistColLiftMap L FC.f_eq
  let G := freeExtTwistGrMap BV FV BU FU T ρ₀ ρ hbase hlen 1
  obtain ⟨g, hgq, hgm, hgd, hge⟩ := exists_push_comp_qi (envMap χV) (envMap ρ₀) FC.K hpush
    (envMap (ρ₀.comp χV)) (dlp_envMap_comp ρ₀ χV)
  have hΦd : ∀ x, (twistBimDGM T (TwistCol.module FU.K)).d (Φ.toFun x) = Φ.toFun ((TwistCol.module _).d x) :=
    fun x ↦ (LinearMap.congr_fun Φ.map_d x).symm
  have h1 : LinQI (TwistCol.module FV.K) (twistBimDGM T (TwistCol.module FU.K)) (Φ.toFun.comp g) :=
    hgq.comp hL hgm hgd Φ.map_grading hΦd
  have h2 : LinQI (TwistCol.module FV.K) (twistRowMod T ρ₀ (extColMod BU FU T 1))
      ((gr1RowLin BU FU T ρ₀).comp (Φ.toFun.comp g)) :=
    h1.comp (gr1RowLin_qi BU FU T ρ₀) (fun m x hx ↦ Φ.map_grading m _ (hgm m x hx))
      (fun x ↦ (hΦd _).trans (congrArg _ (hgd x))) (gr1RowLin_mem BU FU T ρ₀) (gr1RowLin_d BU FU T ρ₀)
  have hsq : ∀ m x, x ∈ (TwistCol.module FV.K).grading m →
      ((gr1RowLin BU FU T ρ₀).comp (Φ.toFun.comp g)) x = (G.toFun.comp (genOne BV FV)) x := fun m x hx ↦ by
    have hx' : ∀ s, (envMap ρ₀).toAlgebraHom (TwistCol.ent FV.K x s) ∈
        (E (TwistEnd.dga T)).grading (m - FC.K.deg s) := fun s ↦ (envMap ρ₀).map_grading _ _ (hx s)
    have hΦ : Φ.toFun (g x) = ∑ s, (show (twistBimDGM T (TwistCol.module FU.K)).M from
        DirectSum.of (TwistBim T (TwistCol.module FU.K)) _
          (TwistBim.envAct T (TwistCol.module FU.K) (L.κ s) (hx' s))) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hge x s]
      exact twistBimDGM_of_smul T (TwistCol.module FU.K) (L.κ s) (hx' s)
    refine gr1Ent_ext fun j l ↦ ?_
    let ev : (twistRowMod T ρ₀ (extColMod BU FU T 1)).M →ₗ[R] (freeExtDGA BU FU).A :=
      { toFun := fun y ↦ gr1Ent BU FU T ρ₀ y j l, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hl : ev (gr1RowLin BU FU T ρ₀ (Φ.toFun (g x))) = ∑ s, genLin BU FU
        (TwistBim.envActEntry T _ (L.κ s) j l ((envMap ρ₀).toAlgebraHom (TwistCol.ent FV.K x s))) := by
      rw [hΦ, map_sum, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ congrArg ev (gr1RowLin_of BU FU T ρ₀ _)
    have hr : ρ.toAlgebraHom (genLin BV FV x) = ∑ s, envAct _ (FC.K.deg s)
        (ρ.toAlgebraHom (freeExtGen BV FV s)) ((envMap ρ).toAlgebraHom
          ((envMap (freeExtIncl BV FV)).toAlgebraHom (TwistCol.ent FV.K x s))) := by
      rw [genLin_apply, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ envAct_map _ _ _ _
    change ev (gr1RowLin BU FU T ρ₀ (Φ.toFun (g x))) =
      proj1 BU FU (tval BU χU hU FC T j l (ρ.toAlgebraHom (genLin BV FV x)))
    rw [hl, hr, map_sum, map_sum]
    exact Finset.sum_congr rfl fun s _ ↦ genLin_envActEntry BV BU χV hV χU hU FC T hbase _ _
      (genLin_gr1Gen BV BU χV hV χU hU FC T ρ s) j l _
  refine (h2.congr hsq).of_comp (fun x y h ↦ genLin_injective BV FV (congrArg Subtype.val h))
    (fun m x hx ↦ genLin_mem BV FV hx) (fun x ↦ Subtype.ext (proj1_d_genLin BV FV x)) fun m y hy ↦ ?_
  refine ⟨genInv BV FV y.1, genInv_mem BV FV hy, Subtype.ext ?_⟩
  exact (genLin_genInv BV FV y.1).trans y.2

end Lift

end IntegralARC.Crossing
