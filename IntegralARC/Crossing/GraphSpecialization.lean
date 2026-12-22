/-
Copyright (c) 2026 Integral ARC Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegralARC.Crossing.Specialization

/-! # Specialization of the crossing graph modules

The graph action is defined by integral formulas. Apply its change of
scalars in each tensor factor and restrict along the crossing isomorphism.
-/

@[expose] public noncomputable section

namespace IntegralARC.Crossing

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open TauCeti TauCeti.PathAlgebra MulOpposite
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule
  DifferentialGraded.Bimodule
open IntegralARC.Kernel hiding GradedComplex
open IntegralARC.Lift IntegralARC.Line IntegralARC.Kernel.TwistCol
  IntegralARC.Kernel.Env IntegralARC.ProjectiveLine IntegralARC.PuncturedSquare
open IntegralARC.BaseChange
open scoped TensorProduct DirectSum GradedTensorProduct BigOperators

set_option backward.isDefEq.respectTransparency false

attribute [local instance 10000] DifferentialGradedModule.instPretriangulatedHomotopyCategory'
attribute [local instance] IntegralARC.DGUtil.dgDerivedLocallySmall

attribute [local instance 10000] altAlgModHigh altModModHigh

/-- Coordinatewise `Int.cast` specialization of `(graphRaw ℤ n).Carrier` into `(graphRaw R n).Carrier`. -/
def bcGraphSpec (R : Type) [CommRing R] (n : ℕ) :
    (graphModPin ℤ n).M →+ (graphModPin R n).M where
  toFun x v := (fun i ↦ ((x v).1 i : R), fun j ↦ ((x v).2 j : R))
  map_zero' := funext fun _ ↦ Prod.ext (funext fun _ ↦ Int.cast_zero) (funext fun _ ↦ Int.cast_zero)
  map_add' _ _ := funext fun _ ↦
    Prod.ext (funext fun _ ↦ Int.cast_add _ _) (funext fun _ ↦ Int.cast_add _ _)

private lemma cast_branch {R : Type} [CommRing R] (p : Prop) [Decidable p] (x : p → ℤ) :
    ((if h : p then x h else 0 : ℤ) : R) = if h : p then (x h : R) else 0 := by
  split <;> simp

lemma bcGraphSpec_act00 (R : Type) [CommRing R] (n : ℕ) (l : P1Label) (hl : l.deg = 0)
    (v : Fin (graphDim0 n l.tgt) → ℤ) (j : Fin (graphDim0 n l.src)) :
    graphAct00 R n l hl (fun i ↦ (v i : R)) j = ((graphAct00 ℤ n l hl v j : ℤ) : R) := by
  cases l with
  | kron w b =>
    fin_cases w <;> cases b <;> rcases n with _ | _ | _ | n
    all_goals simp [graphAct00, polyMulX, polyMulY, mkLM]
    all_goals first | (fin_cases j <;> first | exact Int.cast_zero.symm | rfl) | (split_ifs <;> simp)
  | h1 | iota1 =>
    rcases n with _ | _ | n <;> simp [graphAct00, mkLM, cast_branch]
  | iota00 | iota01 => cases n <;> simp [graphAct00, mkLM]
  | abv w k =>
    fin_cases w <;> rcases n with _ | _ | _ | n <;> simp [graphAct00, mkLM, cast_branch]
  | c k => simp [graphAct00, mkLM]
  | q w k => fin_cases w <;> simp [graphAct00, mkLM]
  | t | g | mn _ | vz _ _ => simp [graphAct00]
  | _ => dsimp [P1Label.deg] at hl; omega

lemma bcGraphSpec_act11 (R : Type) [CommRing R] (n : ℕ) (l : P1Label) (hl : l.deg = 0)
    (v : Fin (graphDim1 n l.tgt) → ℤ) (j : Fin (graphDim1 n l.src)) :
    graphAct11 R n l hl (fun i ↦ (v i : R)) j = ((graphAct11 ℤ n l hl v j : ℤ) : R) := by
  cases l with
  | kron w b =>
    fin_cases w <;> cases b <;> rcases n with _ | _ | _ | n <;>
      simp [graphAct11, dualMulX, dualMulY]
  | h1 | iota00 | iota01 | iota1 =>
    rcases n with _ | _ | _ | n <;> simp [graphAct11, mkLM]
  | abv _ _ | c _ | mn _ | t | g | q _ _ | vz _ _ => simp [graphAct11]
  | _ => dsimp [P1Label.deg] at hl; omega

lemma bcGraphSpec_act10 (R : Type) [CommRing R] (n : ℕ) (l : P1Label) (hl : l.deg = -1)
    (v : Fin (graphDim1 n l.tgt) → ℤ) (j : Fin (graphDim0 n l.src)) :
    graphAct10 R n l hl (fun i ↦ (v i : R)) j = ((graphAct10 ℤ n l hl v j : ℤ) : R) := by
  cases l with
  | h0 | iotaR0 | iotaRY | rel2 | rel7_0 | rel7_1 =>
    rcases n with _ | _ | _ | n <;> simp [graphAct10, mkLM, cast_branch]
  | abvR w k =>
    fin_cases w <;> rcases n with _ | _ | _ | n <;> simp [graphAct10, mkLM] <;> split_ifs <;> simp
  | iotaRX | cR _ | mnR _ _ | eta | qR _ _ | vzR _ _
  | rel1 _ | rel3 _ | rel4 _ | rel5 _ | rel6 _ => simp [graphAct10]
  | _ => dsimp [P1Label.deg] at hl; omega

lemma bcGraphSpec_act (R : Type) [CommRing R] (n : ℕ) (a : (p1PinFD ℤ).toDGA.A)
    (x : (graphModPin ℤ n).M) :
    let _ := (graphModPin ℤ n).rmodule
    let _ := (graphModPin R n).rmodule
    bcGraphSpec R n (op a • x) = op (bcSpec (bcP1PinIso R) a) • bcGraphSpec R n x := by
  let _ := (graphModPin ℤ n).rmodule; let _ := (graphModPin R n).rmodule
  let : Quiver.{0} (Fin 8) := p1DiagQuiver true
  have hpath : ∀ {i j : Fin 8} (p : Quiver.Path (V := Fin 8) i j) (x : (graphModPin ℤ n).M),
      bcGraphSpec R n (((graphRaw ℤ n).action true (ofPath (k := ℤ) (Q := Fin 8) ⟨i, j, p⟩)).unop x) =
        ((graphRaw R n).action true (ofPath (k := R) (Q := Fin 8) ⟨i, j, p⟩)).unop (bcGraphSpec R n x) := by
    intro i j p
    induction p with
    | nil =>
      intro x
      rw [← vertexIdempotent_eq_ofPath, ← vertexIdempotent_eq_ofPath,
        P1ZeroDiffRaw.action_vertexIdempotent, P1ZeroDiffRaw.action_vertexIdempotent]
      funext w
      by_cases hw : w = i
      · subst hw; simp [P1ZeroDiffRaw.projV_apply_self, bcGraphSpec, P1V.toFin]
      · simp [P1ZeroDiffRaw.projV_apply_ne _ hw, bcGraphSpec, P1V.toFin]; exact ⟨rfl, rfl⟩
    | @cons k j p e ih =>
      intro x
      rw [show (ofPath (k := ℤ) (Q := Fin 8) ⟨i, j, p.cons e⟩) =
          ofArrow (k := ℤ) e * ofPath (k := ℤ) ⟨i, k, p⟩ from (ofArrow_mul_ofPath e p).symm,
        show (ofPath (k := R) (Q := Fin 8) ⟨i, j, p.cons e⟩) =
          ofArrow (k := R) e * ofPath (k := R) ⟨i, k, p⟩ from (ofArrow_mul_ofPath e p).symm,
        map_mul, map_mul, MulOpposite.unop_mul, MulOpposite.unop_mul,
        mul_apply_eq_comp, mul_apply_eq_comp, ih]
      congr 1
      rw [P1ZeroDiffRaw.action_ofArrow, P1ZeroDiffRaw.action_ofArrow]
      funext w
      by_cases hw : w = e.1.src
      · subst hw
        simp only [bcGraphSpec, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
          P1ZeroDiffRaw.labelEnd_apply_self, graphRaw]
        split_ifs with h0 h1
        · exact Prod.ext (funext fun r ↦ (bcGraphSpec_act00 R n e.1 h0 _ r).symm)
            (funext fun r ↦ (bcGraphSpec_act11 R n e.1 h0 _ r).symm)
        · exact Prod.ext (funext fun r ↦ (bcGraphSpec_act10 R n e.1 h1 _ r).symm)
            (funext fun _ ↦ Int.cast_zero)
        · exact Prod.ext (funext fun _ ↦ Int.cast_zero) (funext fun _ ↦ Int.cast_zero)
      · simp [P1ZeroDiffRaw.labelEnd_apply_ne _ hw, bcGraphSpec]; exact ⟨rfl, rfl⟩
  induction a using TauCeti.PathAlgebra.induction_linear with
  | zero => simp [map_zero]
  | add a₁ a₂ h₁ h₂ => simp only [MulOpposite.op_add, add_smul, map_add, h₁, h₂]
  | single p z =>
    let ap : (p1PinFD ℤ).toDGA.A := ofPath (k := ℤ) (Q := Fin 8) p
    let apR : (p1PinFD R).toDGA.A := ofPath (k := R) (Q := Fin 8) p
    rw [show (TauCeti.PathAlgebra.single p z : (p1PinFD ℤ).toDGA.A) = z • ap from single_eq_smul_ofPath p z]
    change bcGraphSpec R n (((graphRaw ℤ n).action true (z • ap)).unop x) =
      ((graphRaw R n).action true (bcSpec (bcP1PinIso R) (z • ap))).unop (bcGraphSpec R n x)
    rw [map_zsmul ((graphRaw ℤ n).action true), map_zsmul (bcSpec (bcP1PinIso R)),
      map_zsmul ((graphRaw R n).action true), MulOpposite.unop_smul, MulOpposite.unop_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul]
    exact congrArg (z • ·) (by
      rw [show bcSpec (bcP1PinIso R) ap = apR from bcP1PinIso_spec_ofPath R p]
      exact hpath p.2.2 x)

lemma bcGraphSpec_mem (R : Type) [CommRing R] (n : ℕ) (q : ℤ) (x : (graphModPin ℤ n).M)
    (hx : x ∈ (graphModPin ℤ n).grading q) : bcGraphSpec R n x ∈ (graphModPin R n).grading q := by
  change x ∈ (graphRaw ℤ n).degSub q at hx
  change bcGraphSpec R n x ∈ (graphRaw R n).degSub q
  simp only [P1ZeroDiffRaw.degSub] at hx ⊢
  split_ifs at hx ⊢
  · intro v; funext j; change ((x v).2 j : R) = 0; rw [show (x v).2 = 0 from hx v]; simp
  · intro v; funext i; change ((x v).1 i : R) = 0; rw [show (x v).1 = 0 from hx v]; simp
  · rw [Submodule.mem_bot] at hx ⊢; rw [hx, map_zero]

/-- `R`-linear equivalence `R ⊗[ℤ] AsAb (crossingGraphMod ℤ n).M ≃ₗ[R] (crossingGraphMod R n).M`. -/
def bcGraphModPinEquiv (R : Type) [CommRing R] (n : ℕ) :
    (R ⊗[ℤ] AsAb (graphModPin ℤ n).M) ≃ₗ[R] (graphModPin R n).M :=
  let fwd : (R ⊗[ℤ] AsAb (graphModPin ℤ n).M) →ₗ[R] (graphModPin R n).M :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun r ↦
          { toFun := fun x ↦ r • bcGraphSpec R n x.val
            map_add' := fun x y ↦ by change r • bcGraphSpec R n (x.val + y.val) = _; rw [map_add, smul_add]
            map_smul' := fun c x ↦ by
              change r • bcGraphSpec R n (c • x.val) = c • (r • bcGraphSpec R n x.val)
              rw [map_zsmul, smul_comm] }
        map_add' := fun r s ↦ LinearMap.ext fun x ↦ add_smul r s _
        map_smul' := fun r s ↦ LinearMap.ext fun x ↦ mul_smul r s _ }
  let inv : (graphModPin R n).M →ₗ[R] (R ⊗[ℤ] AsAb (graphModPin ℤ n).M) :=
    { toFun := fun y ↦ ∑ v : Fin 8,
        ((∑ a : Fin (graphDim0 n v), (y v).1 a ⊗ₜ[ℤ] (⟨rawBasis0 (graphRaw ℤ n) v a⟩ : AsAb _)) +
         (∑ b : Fin (graphDim1 n v), (y v).2 b ⊗ₜ[ℤ] (⟨rawBasis1 (graphRaw ℤ n) v b⟩ : AsAb _)))
      map_add' := fun y₁ y₂ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ ↦ by
          change (∑ a : Fin (graphDim0 n v), ((y₁ v).1 a + (y₂ v).1 a) ⊗ₜ[ℤ] _) +
              (∑ b : Fin (graphDim1 n v), ((y₁ v).2 b + (y₂ v).2 b) ⊗ₜ[ℤ] _) = _
          simp only [TensorProduct.add_tmul, Finset.sum_add_distrib]; abel
      map_smul' := fun r y ↦ by
        change ∑ v : Fin 8, _ = r • ∑ v : Fin 8, _
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun v _ ↦ by
          change (∑ a : Fin (graphDim0 n v), (r * (y v).1 a) ⊗ₜ[ℤ] _) +
              (∑ b : Fin (graphDim1 n v), (r * (y v).2 b) ⊗ₜ[ℤ] _) =
            r • ((∑ a : Fin (graphDim0 n v), (y v).1 a ⊗ₜ[ℤ] _) +
              (∑ b : Fin (graphDim1 n v), (y v).2 b ⊗ₜ[ℤ] _))
          rw [smul_add, Finset.smul_sum, Finset.smul_sum]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun a _ ↦ by rw [← smul_eq_mul, TensorProduct.smul_tmul'])
            (Finset.sum_congr rfl fun b _ ↦ by rw [← smul_eq_mul, TensorProduct.smul_tmul']) }
  have hb0 : ∀ (v : Fin 8) (a : Fin (graphDim0 n v)),
      bcGraphSpec R n (rawBasis0 (graphRaw ℤ n) v a) = rawBasis0 (graphRaw R n) v a := by
    intro v a; funext w; by_cases hw : w = v
    · subst hw; simp only [bcGraphSpec, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        rawBasis0_apply_self]
      exact Prod.ext (funext fun i ↦ by by_cases h : i = a <;> simp [h])
        (funext fun _ ↦ Int.cast_zero)
    · simp only [bcGraphSpec, AddMonoidHom.coe_mk, ZeroHom.coe_mk, rawBasis0_apply_ne _ hw]
      exact Prod.ext (funext fun _ ↦ Int.cast_zero) (funext fun _ ↦ Int.cast_zero)
  have hb1 : ∀ (v : Fin 8) (b : Fin (graphDim1 n v)),
      bcGraphSpec R n (rawBasis1 (graphRaw ℤ n) v b) = rawBasis1 (graphRaw R n) v b := by
    intro v b; funext w; by_cases hw : w = v
    · subst hw; simp only [bcGraphSpec, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        rawBasis1_apply_self]
      exact Prod.ext (funext fun _ ↦ Int.cast_zero)
        (funext fun j ↦ by by_cases h : j = b <;> simp [h])
    · simp only [bcGraphSpec, AddMonoidHom.coe_mk, ZeroHom.coe_mk, rawBasis1_apply_ne _ hw]
      exact Prod.ext (funext fun _ ↦ Int.cast_zero) (funext fun _ ↦ Int.cast_zero)
  LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun y ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, inv, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, map_add]
      conv_rhs => rw [raw_expand (graphRaw R n) y]
      exact Finset.sum_congr rfl fun v _ ↦ congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun a _ ↦ by
          change (y v).1 a • bcGraphSpec R n (rawBasis0 (graphRaw ℤ n) v a) = _; rw [hb0])
        (Finset.sum_congr rfl fun b _ ↦ by
          change (y v).2 b • bcGraphSpec R n (rawBasis1 (graphRaw ℤ n) v b) = _; rw [hb1]))
    (LinearMap.ext fun t ↦ by
      induction t using TensorProduct.inductionOn with
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul r x =>
        obtain ⟨x⟩ := x
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        change inv (r • bcGraphSpec R n x) = r ⊗ₜ[ℤ] ⟨x⟩
        rw [inv.map_smul]
        have h1 : inv (bcGraphSpec R n x) = (1 : R) ⊗ₜ[ℤ] ⟨x⟩ := by
          change ∑ v : Fin 8,
              ((∑ a : Fin (graphDim0 n v), ((x v).1 a : R) ⊗ₜ[ℤ] (⟨rawBasis0 (graphRaw ℤ n) v a⟩ : AsAb _)) +
               (∑ b : Fin (graphDim1 n v), ((x v).2 b : R) ⊗ₜ[ℤ] (⟨rawBasis1 (graphRaw ℤ n) v b⟩ : AsAb _))) = _
          have hz : ∀ (c : ℤ) (u : (graphModPin ℤ n).M),
              (c : R) ⊗ₜ[ℤ] (⟨u⟩ : AsAb _) = (1 : R) ⊗ₜ[ℤ] (⟨c • u⟩ : AsAb _) := fun c u ↦ by
            rw [show (c : R) = c • (1 : R) from (zsmul_one c).symm, TensorProduct.smul_tmul]; rfl
          simp only [hz, ← TensorProduct.tmul_sum, ← TensorProduct.tmul_add]
          congr 1; apply AsAb.ext
          have hv : ∀ {α : Type} (s : Finset α) (g : α → AsAb (graphModPin ℤ n).M),
              (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := by
            intro α s g; classical
            induction s using Finset.induction_on with
            | empty => rfl
            | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AsAb.val_add, ih]
          rw [hv]; simp only [AsAb.val_add, hv]
          exact (raw_expand (graphRaw ℤ n) x).symm
        rw [h1, TensorProduct.smul_tmul', smul_eq_mul, mul_one])


/-- Extend scalars on a tensor square by using the two given copies of the
comparison map. -/
def bcTensorModEquiv (R : Type) [CommRing R] {X X' : Type}
    [AddCommGroup X] [AddCommGroup X'] [Module R X']
    (e : (R ⊗[ℤ] AsAb X) ≃ₗ[R] X') :
    (R ⊗[ℤ] AsAb (X ⊗[ℤ] X)) ≃ₗ[R] (X' ⊗[R] X') :=
  let f := LinearEquiv.baseChange ℤ R _ _ AsAb.wrap ≪≫ₗ e
  LinearEquiv.baseChange ℤ R _ _ AsAb.wrap.symm ≪≫ₗ
    TensorProduct.AlgebraTensorModule.distribBaseChange ℤ R X X ≪≫ₗ TensorProduct.congr f f

/-- Strict DG module base-change isomorphism for `crossingGraphMod`:
`baseChangeDGMod R (crossingGraphMod ℤ n) ≅ restrictScalars (bcCrossingIso R).fwd (crossingGraphMod R n)`. -/
def bcCrossingGraphModIso (R : Type) [CommRing R] (n : ℕ) :
    baseChangeDGMod R (crossingGraphMod ℤ n) ≅
      restrictScalars (bcCrossingIso R).fwd (crossingGraphMod R n) :=
  let Lz := graphModPin ℤ n
  let Lr := graphModPin R n
  let sp := bcGraphSpec R n
  let eL := bcGraphModPinEquiv R n
  let eqv : (R ⊗[ℤ] AsAb (crossingGraphMod ℤ n).M) ≃ₗ[R] (crossingGraphMod R n).M :=
    bcTensorModEquiv R eL
  have heqv_tmul : ∀ (x y : Lz.M),
      eqv ((1 : R) ⊗ₜ[ℤ] ⟨x ⊗ₜ[ℤ] y⟩) = sp x ⊗ₜ[R] sp y := fun x y ↦ by
    change eL ((1 : R) ⊗ₜ[ℤ] ⟨x⟩) ⊗ₜ[R] eL ((1 : R) ⊗ₜ[ℤ] ⟨y⟩) = _
    have heL1 : ∀ z : Lz.M, eL ((1 : R) ⊗ₜ[ℤ] ⟨z⟩) = sp z := fun z ↦ by
      change (1 : R) • sp z = sp z; exact one_smul R _
    rw [heL1, heL1]
  bcModIsoOfEquiv (bcCrossingIso R) (crossingGraphMod ℤ n) (crossingGraphMod R n) eqv
    (fun q z hz ↦ by
      refine Submodule.span_induction ?_
        (by
          rw [show (1 : R) ⊗ₜ[ℤ] (⟨0⟩ : AsAb (Lz.M ⊗[ℤ] Lz.M)) = 0 from
            TensorProduct.tmul_zero (R := ℤ) (N := AsAb _) (1 : R), map_zero]
          exact Submodule.zero_mem _)
        (fun u v _ _ hu hv ↦ by
          rw [show (1 : R) ⊗ₜ[ℤ] (⟨u + v⟩ : AsAb _) = (1 : R) ⊗ₜ[ℤ] ⟨u⟩ + (1 : R) ⊗ₜ[ℤ] ⟨v⟩ from
            TensorProduct.tmul_add (R := ℤ) _ _ _, eqv.map_add]
          exact Submodule.add_mem _ hu hv)
        (fun c u _ hu ↦ by
          rw [show (1 : R) ⊗ₜ[ℤ] (⟨c • u⟩ : AsAb (Lz.M ⊗[ℤ] Lz.M)) =
              c • ((1 : R) ⊗ₜ[ℤ] (⟨u⟩ : AsAb (Lz.M ⊗[ℤ] Lz.M))) from
            TensorProduct.tmul_smul c (1 : R) (⟨u⟩ : AsAb (Lz.M ⊗[ℤ] Lz.M)), map_zsmul]
          exact zsmul_mem hu c) hz
      rintro _ ⟨p, r, x, y, hx, hy, rfl, rfl⟩
      rw [heqv_tmul]
      exact dgExtTmul_mem Lr Lr (bcGraphSpec_mem R n p x hx) (bcGraphSpec_mem R n r y hy))
    (fun z ↦ by
      change eqv ((1 : R) ⊗ₜ[ℤ] ⟨(psGraphMod ℤ n).d z⟩) = (psGraphMod R n).d _
      rw [psGraphMod_d_eq_zero, psGraphMod_d_eq_zero,
        show (1 : R) ⊗ₜ[ℤ] (⟨0⟩ : AsAb (Lz.M ⊗[ℤ] Lz.M)) = 0 from
          TensorProduct.tmul_zero (R := ℤ) (N := AsAb _) (1 : R),
        map_zero])
    (fun b z ↦ by
      let aZ : (p1AA ℤ).A := (crossingProjAA ℤ).toAlgebraHom b
      have ha_eq : (crossingProjAA R).toAlgebraHom (bcSpec (bcCrossingIso R) b) =
          bcSpec (bcP1AAIso R) aZ := (bcCrossingIso_spec_projAA R b).symm
      change eqv ((1 : R) ⊗ₜ[ℤ] ⟨dgExtAct Lz Lz aZ z⟩) =
        dgExtAct Lr Lr ((crossingProjAA R).toAlgebraHom (bcSpec (bcCrossingIso R) b))
          (eqv ((1 : R) ⊗ₜ[ℤ] ⟨z⟩))
      rw [ha_eq]
      refine dgaTensor_induction (p1PinFD ℤ).toDGA (p1PinFD ℤ).toDGA
        (P := fun a ↦ ∀ w : Lz.M ⊗[ℤ] Lz.M,
          eqv ((1 : R) ⊗ₜ[ℤ] ⟨dgExtAct Lz Lz a w⟩) =
            dgExtAct Lr Lr (bcSpec (bcP1AAIso R) a) (eqv ((1 : R) ⊗ₜ[ℤ] ⟨w⟩)))
        (fun w ↦ by
          simp only [map_zero, LinearMap.zero_apply]
          rw [show (1 : R) ⊗ₜ[ℤ] (⟨0⟩ : AsAb (Lz.M ⊗[ℤ] Lz.M)) = 0 from
            TensorProduct.tmul_zero (R := ℤ) (N := AsAb _) (1 : R), map_zero])
        (fun a₁ a₂ h₁ h₂ w ↦ by
          simp only [map_add, LinearMap.add_apply]
          rw [show (1 : R) ⊗ₜ[ℤ] (⟨dgExtAct Lz Lz a₁ w + dgExtAct Lz Lz a₂ w⟩ : AsAb _) =
            (1 : R) ⊗ₜ[ℤ] ⟨dgExtAct Lz Lz a₁ w⟩ + (1 : R) ⊗ₜ[ℤ] ⟨dgExtAct Lz Lz a₂ w⟩ from
            TensorProduct.tmul_add (R := ℤ) _ _ _, eqv.map_add, h₁ w, h₂ w])
        (fun r _ a₁ a₂ w ↦ ?_) aZ z
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ h₁ h₂ =>
        rw [map_add, show (1 : R) ⊗ₜ[ℤ] (⟨dgExtAct Lz Lz _ w₁ + dgExtAct Lz Lz _ w₂⟩ : AsAb _) =
            (1 : R) ⊗ₜ[ℤ] ⟨dgExtAct Lz Lz _ w₁⟩ + (1 : R) ⊗ₜ[ℤ] ⟨dgExtAct Lz Lz _ w₂⟩ from
            TensorProduct.tmul_add (R := ℤ) _ _ _, eqv.map_add,
          show (1 : R) ⊗ₜ[ℤ] (⟨w₁ + w₂⟩ : AsAb _) = (1 : R) ⊗ₜ[ℤ] ⟨w₁⟩ + (1 : R) ⊗ₜ[ℤ] ⟨w₂⟩ from
            TensorProduct.tmul_add (R := ℤ) _ _ _, eqv.map_add, map_add, h₁, h₂]
      | tmul x y =>
        induction y using DirectSum.Decomposition.inductionOn Lz.grading with
        | zero =>
          simp only [TensorProduct.tmul_zero, map_zero]
          rw [show (1 : R) ⊗ₜ[ℤ] (⟨0⟩ : AsAb (Lz.M ⊗[ℤ] Lz.M)) = 0 from
            TensorProduct.tmul_zero (R := ℤ) (N := AsAb _) (1 : R), map_zero, map_zero]
        | add y₁ y₂ h₁ h₂ =>
          simp only [TensorProduct.tmul_add, map_add]
          rw [show (1 : R) ⊗ₜ[ℤ] (⟨dgExtAct Lz Lz _ (x ⊗ₜ[ℤ] y₁) + dgExtAct Lz Lz _ (x ⊗ₜ[ℤ] y₂)⟩ : AsAb _) =
              (1 : R) ⊗ₜ[ℤ] ⟨_⟩ + (1 : R) ⊗ₜ[ℤ] ⟨_⟩ from TensorProduct.tmul_add (R := ℤ) _ _ _,
            eqv.map_add, show (1 : R) ⊗ₜ[ℤ] (⟨x ⊗ₜ[ℤ] y₁ + x ⊗ₜ[ℤ] y₂⟩ : AsAb _) =
              (1 : R) ⊗ₜ[ℤ] ⟨_⟩ + (1 : R) ⊗ₜ[ℤ] ⟨_⟩ from TensorProduct.tmul_add (R := ℤ) _ _ _,
            eqv.map_add, map_add, h₁, h₂]; rfl
        | @homogeneous q y =>
          rw [dgExtAct_tmul Lz Lz a₁ a₂.1 x y, heqv_tmul,
            show bcSpec (bcP1AAIso R) (GradedTensorProduct.of ℤ (p1PinFD ℤ).toDGA.grading
                (p1PinFD ℤ).toDGA.grading (a₁.1 ⊗ₜ[ℤ] a₂.1)) =
              GradedTensorProduct.of R (p1PinFD R).toDGA.grading (p1PinFD R).toDGA.grading
                (bcSpec (bcP1PinIso R) a₁.1 ⊗ₜ[R] bcSpec (bcP1PinIso R) a₂.1) from
              bcTensorDGA_spec_tmul (bcP1PinIso R) (bcP1PinIso R) a₁.1 a₂.1,
            dgExtAct_tmul Lr Lr ⟨bcSpec (bcP1PinIso R) a₁.1, bcSpec_mem (bcP1PinIso R) a₁.2⟩
              (bcSpec (bcP1PinIso R) a₂.1) (sp x) ⟨sp y.1, bcGraphSpec_mem R n q y.1 y.2⟩,
            show (1 : R) ⊗ₜ[ℤ] (⟨((r * q).negOnePow : ℤ) • _⟩ : AsAb (Lz.M ⊗[ℤ] Lz.M)) =
              ((r * q).negOnePow : ℤ) • ((1 : R) ⊗ₜ[ℤ] ⟨_⟩) from
              TensorProduct.tmul_smul ((r * q).negOnePow : ℤ) (1 : R) _,
            map_zsmul, heqv_tmul, bcGraphSpec_act, bcGraphSpec_act])

end IntegralARC.Crossing
