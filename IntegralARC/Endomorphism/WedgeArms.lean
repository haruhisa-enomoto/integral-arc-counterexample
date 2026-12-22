module

public import IntegralARC.Endomorphism.WedgeActions
public import IntegralARC.Endomorphism.ExtMaps
public import IntegralARC.Endomorphism.PushoutExt

/-! # The self-extensions of the wedge module (Lemma 5.4)

Both arms send the augmentation line M to the same module P. Restricting
to the two outer vertices identifies each positive self-Ext group of P
with two copies of the corresponding group of M. The arms give the two
coordinate inclusions. In degree zero both act by the same scalars.
-/

@[expose] public noncomputable section

namespace IntegralARC.Endomorphism

open TensorProduct CategoryTheory CategoryTheory.Abelian MulOpposite

universe u

namespace WedgeAlg

section Functors

variable (R : Type u) [CommRing R] (A : Type u) [Ring A] [Algebra R A]

section SelfExtensions

variable (ε : A →ₐ[R] R)

/-- Canonical `WedgeAlg`-module `P := Arm1Obj R A ε (AugModR R A ε)`. -/
abbrev WedgeP : Type u := Arm1Obj R A ε (AugModR R A ε)

/-- Isomorphism `H₂(M) ≅ P` (since `ε (algebraMap R A (ε a)) = ε a` on `AugModR R A ε`). -/
def arm2ToP : (armFunctor₂ R A ε).obj (ModuleCat.of A (AugModR R A ε)) ≅
    ModuleCat.of (WedgeAlg R A) (WedgeP R A ε) :=
  LinearEquiv.toModuleIso
    { toFun := fun x ↦ ⟨x.x₁, x.x₂, x.x₀⟩
      invFun := fun y ↦ ⟨y.x₁, y.x₂, y.x₀⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun w x ↦ by
        apply ArmObj.ext
        · apply AugModR.ext; simp
        · apply AugModR.ext; simp
        · apply AugModR.ext; simp }

lemma e₁_smul_arm {φ ψ : A →ₐ[R] A} {N : Type u} [AddCommGroup N] [Module A N]
    (x : ArmObj R A φ ψ N) :
    (TriAlg3.e₁ : WedgeAlg R A) • x = ⟨x.x₁, 0, 0⟩ := by
  apply ArmObj.ext <;> simp [TriAlg3.e₁]

/-- At vertex 1 the diagram is restriction along φ. -/
def eval₁ArmIso (φ ψ : A →ₐ[R] A) :
    armFunctor R A φ ψ ⋙ TriAlg3.eval₁ ≅ ModuleCat.restrictScalars φ.toRingHom :=
  NatIso.ofComponents
    (fun N ↦ ModuleCat.isoMk
      (AddEquiv.toAddCommGrpIso
        { toFun := fun x ↦ x.1.x₁
          invFun := fun n ↦ ⟨⟨n, 0, 0⟩, e₁_smul_arm R A (⟨n, 0, 0⟩ : ArmObj R A φ ψ N)⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext
            ((e₁_smul_arm R A (x : ArmObj R A φ ψ N)).symm.trans hx)
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl })
      fun _ ↦ by ext _; rfl)
    fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

lemma e₂_smul_arm {φ ψ : A →ₐ[R] A} {N : Type u} [AddCommGroup N] [Module A N]
    (x : ArmObj R A φ ψ N) :
    (TriAlg3.e₂ : WedgeAlg R A) • x = ⟨0, x.x₂, 0⟩ := by
  apply ArmObj.ext <;> simp [TriAlg3.e₂]

/-- At vertex 2 the diagram is restriction along ψ. -/
def eval₂ArmIso (φ ψ : A →ₐ[R] A) :
    armFunctor R A φ ψ ⋙ TriAlg3.eval₂ ≅ ModuleCat.restrictScalars ψ.toRingHom :=
  NatIso.ofComponents
    (fun N ↦ ModuleCat.isoMk
      (AddEquiv.toAddCommGrpIso
        { toFun := fun x ↦ x.1.x₂
          invFun := fun n ↦ ⟨⟨0, n, 0⟩, e₂_smul_arm R A (⟨0, n, 0⟩ : ArmObj R A φ ψ N)⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext
            ((e₂_smul_arm R A (x : ArmObj R A φ ψ N)).symm.trans hx)
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl })
      fun _ ↦ by ext _; rfl)
    fun _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- On the same arm, evaluation is naturally the identity. -/
def eval₁Arm₁NatIso :
    armFunctor₁ R A ε ⋙ TriAlg3.eval₁ ≅ 𝟭 (ModuleCat.{u} A) :=
  eval₁ArmIso R A (AlgHom.id R A) (scalarProjection R A ε) ≪≫
    ModuleCat.restrictScalarsId' _ rfl

def eval₂Arm₂NatIso :
    armFunctor₂ R A ε ⋙ TriAlg3.eval₂ ≅ 𝟭 (ModuleCat.{u} A) :=
  eval₂ArmIso R A (scalarProjection R A ε) (AlgHom.id R A) ≪≫
    ModuleCat.restrictScalarsId' _ rfl

/-- On the opposite arm, evaluation factors through the base ring. -/
def eval₂Arm₁NatIso :
    armFunctor₁ R A ε ⋙ TriAlg3.eval₂ ≅
      InflateAug.forgetToR R A ⋙ InflateAug.functor R A ε :=
  eval₂ArmIso R A (AlgHom.id R A) (scalarProjection R A ε) ≪≫
    ModuleCat.restrictScalarsComp' ε.toRingHom (algebraMap R A) _ rfl

def eval₁Arm₂NatIso :
    armFunctor₂ R A ε ⋙ TriAlg3.eval₁ ≅
      InflateAug.forgetToR R A ⋙ InflateAug.functor R A ε :=
  eval₁ArmIso R A (scalarProjection R A ε) (AlgHom.id R A) ≪≫
    ModuleCat.restrictScalarsComp' ε.toRingHom (algebraMap R A) _ rfl

/-- Corner evaluation `eval₁ P ≅ M`. -/
def eval₁PIso :
    (TriAlg3.eval₁ (R := R) (S₁ := A) (S₂ := A) (S₀ := R)
      (U₁ := RightReg R A) (U₂ := RightReg R A)).obj
        (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε)) ≅
      ModuleCat.of A (AugModR R A ε) :=
  (eval₁Arm₁NatIso R A ε).app (ModuleCat.of A (AugModR R A ε))

/-- Corner evaluation `eval₂ P ≅ M`. -/
def eval₂PIso :
    (TriAlg3.eval₂ (R := R) (S₁ := A) (S₂ := A) (S₀ := R)
      (U₁ := RightReg R A) (U₂ := RightReg R A)).obj
        (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε)) ≅
      ModuleCat.of A (AugModR R A ε) :=
  ((TriAlg3.eval₂ (R := R) (S₁ := A) (S₂ := A) (S₀ := R)
      (U₁ := RightReg R A) (U₂ := RightReg R A)).mapIso (arm2ToP R A ε).symm) ≪≫
    (eval₂Arm₂NatIso R A ε).app (ModuleCat.of A (AugModR R A ε))

/-- Corner evaluation `eval₀ P ≅ R`. -/
def eval₀PIso :
    (TriAlg3.eval₀ (R := R) (S₁ := A) (S₂ := A) (S₀ := R)
      (U₁ := RightReg R A) (U₂ := RightReg R A)).obj
        (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε)) ≅
      ModuleCat.of R R :=
  LinearEquiv.toModuleIso
    { toFun := fun x ↦ x.1.x₀.val
      invFun := fun r ↦ ⟨⟨0, 0, ⟨r⟩⟩, by
        change (TriAlg3.e₀ : WedgeAlg R A) • (⟨0, 0, ⟨r⟩⟩ : WedgeP R A ε) = ⟨0, 0, ⟨r⟩⟩
        apply ArmObj.ext
        · exact zero_smul A 0
        · apply AugModR.ext; simp [TriAlg3.e₀]
        · apply AugModR.ext; simp [TriAlg3.e₀]⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
        have h1 : x = (TriAlg3.e₀ : WedgeAlg R A) • x := hx.symm
        change (⟨0, 0, ⟨x.x₀.val⟩⟩ : WedgeP R A ε) = x
        conv_rhs => rw [h1]
        apply ArmObj.ext
        · exact (zero_smul A x.x₁).symm
        · apply AugModR.ext; simp [TriAlg3.e₀]
        · apply AugModR.ext; simp [TriAlg3.e₀])
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ by
        change ((⟨0, 0, r, 0, 0⟩ : WedgeAlg R A) • x.1).x₀.val = r * x.1.x₀.val
        simp }

/-- The central line is free over the base ring. -/
lemma ext_succ_R_zero (Y : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (Ext (ModuleCat.of R R) Y (n + 1)) := by
  have hP : Projective (ModuleCat.of R R) :=
    (IsProjective.iff_projective (R := R) R).mp inferInstance
  exact ⟨fun a b ↦ by rw [Ext.eq_zero_of_projective a, Ext.eq_zero_of_projective b]⟩

/-- Forgetting the action identifies M with the base ring. -/
def forgetMIso :
    (InflateAug.forgetToR R A).obj (ModuleCat.of A (AugModR R A ε)) ≅ ModuleCat.of R R :=
  ModuleCat.isoMk (AddEquiv.toAddCommGrpIso (AugModR.toRLinearEquiv (ε := ε)).toAddEquiv)
    fun r ↦ by
      ext x
      let x' : AugModR R A ε := x
      change r * x'.val = ε (algebraMap R A r) * x'.val
      rw [AlgHom.commutes]; rfl

/-- Positive Ext vanishes after forgetting the action on M. -/
lemma ext_succ_forgetM_zero (Y : ModuleCat.{u} R) (n : ℕ) :
    Subsingleton (Ext ((InflateAug.forgetToR R A).obj (ModuleCat.of A (AugModR R A ε))) Y (n + 1)) := by
  exact (ExtMaps.iso (forgetMIso R A ε) (Iso.refl Y) (n + 1)).subsingleton_congr.mpr
    (ext_succ_R_zero R Y n)

open ExtMaps

local notation "Mₐ" => ModuleCat.of A (AugModR R A ε)
local notation "Pₐ" => ModuleCat.of (WedgeAlg R A) (WedgeP R A ε)

/-- Sending a self-extension along the first arm. -/
def arm₁Ext (n : ℕ) : Ext Mₐ Mₐ n →+ Ext Pₐ Pₐ n :=
  (armFunctor₁ R A ε).mapExtAddHom Mₐ Mₐ n

lemma arm₁Ext_apply {n : ℕ} (x : Ext Mₐ Mₐ n) :
    arm₁Ext R A ε n x = x.mapExactFunctor (armFunctor₁ R A ε) := rfl

/-- The two arms agree on Mₐ, so the second sends classes to the same group. -/
def arm₂Ext (n : ℕ) : Ext Mₐ Mₐ n →+ Ext Pₐ Pₐ n :=
  onSelfExt (armFunctor₂ R A ε) (arm2ToP R A ε) n

def eval₁Ext (n : ℕ) : Ext Pₐ Pₐ n →+ Ext Mₐ Mₐ n :=
  onSelfExt TriAlg3.eval₁ (eval₁PIso R A ε) n

def eval₂Ext (n : ℕ) : Ext Pₐ Pₐ n →+ Ext Mₐ Mₐ n :=
  onSelfExt TriAlg3.eval₂ (eval₂PIso R A ε) n

lemma eval₁Ext_arm₁Ext (n : ℕ) (x : Ext Mₐ Mₐ n) :
    eval₁Ext R A ε n (arm₁Ext R A ε n x) = x := by
  erw [eval₁Ext, onSelfExt_apply, arm₁Ext_apply,
    ← Ext.comp_mapExactFunctor x (armFunctor₁ R A ε) TriAlg3.eval₁]
  exact (of_natIso (eval₁Arm₁NatIso R A ε) x).trans (Ext.id_mapExactFunctor x)

lemma eval₂Ext_arm₂Ext (n : ℕ) (x : Ext Mₐ Mₐ n) :
    eval₂Ext R A ε n (arm₂Ext R A ε n x) = x := by
  rw [eval₂Ext, arm₂Ext, onSelfExt_apply, onSelfExt_apply, map_transport,
    transport_transport, ← Ext.comp_mapExactFunctor]
  simp only [eval₂PIso, Iso.trans_inv, Iso.trans_hom, Functor.mapIso_hom, Functor.mapIso_inv,
    Iso.symm_hom, Iso.symm_inv, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id,
    ← Functor.map_comp_assoc]
  exact (of_natIso (eval₂Arm₂NatIso R A ε) x).trans (Ext.id_mapExactFunctor x)

/-- On the opposite arm the map factors through Ext⁺ over R, where Mₐ is free. -/
private lemma opposite_arm_zero {n : ℕ} (x : Ext Mₐ Mₐ (n+1)) :
    x.mapExactFunctor (InflateAug.forgetToR R A ⋙ InflateAug.functor R A ε) = 0 := by
  have h := ext_succ_forgetM_zero R A ε ((InflateAug.forgetToR R A).obj Mₐ) n
  rw [Ext.comp_mapExactFunctor, h.elim (x.mapExactFunctor (InflateAug.forgetToR R A)) 0,
    Ext.mapExactFunctor_zero]

lemma eval₂Ext_arm₁Ext_succ (n : ℕ) (x : Ext Mₐ Mₐ (n+1)) :
    eval₂Ext R A ε (n + 1) (arm₁Ext R A ε (n + 1) x) = 0 := by
  erw [eval₂Ext, onSelfExt_eq_zero_iff, arm₁Ext_apply,
    ← Ext.comp_mapExactFunctor x (armFunctor₁ R A ε) TriAlg3.eval₂]
  exact map_eq_zero_of_natIso (eval₂Arm₁NatIso R A ε) x (opposite_arm_zero R A ε x)

lemma eval₁Ext_arm₂Ext_succ (n : ℕ) (x : Ext Mₐ Mₐ (n+1)) :
    eval₁Ext R A ε (n + 1) (arm₂Ext R A ε (n + 1) x) = 0 := by
  rw [eval₁Ext, arm₂Ext, onSelfExt_eq_zero_iff, onSelfExt_apply, map_transport,
    ← Ext.comp_mapExactFunctor,
    map_eq_zero_of_natIso (eval₁Arm₂NatIso R A ε) x (opposite_arm_zero R A ε x)]
  simp [transport]

/-! ## P is the pushout of the induced modules over the central line -/

local notation "I₁" => Functor.obj (ind₁ R A) Mₐ
local notation "I₂" => Functor.obj (ind₂ R A) Mₐ
local notation "K₀" => Functor.obj (TriAlg3.extZero₀ (R := R) (S₁ := A) (S₂ := A) (S₀ := R)
  (U₁ := RightReg R A) (U₂ := RightReg R A)) (ModuleCat.of R R)

namespace ArmSquare

/-- The common line includes into either induced module at its central vertex. -/
def overlap (i : Outer) : K₀ ⟶ (i.induce R A).obj Mₐ :=
  ModuleCat.homMk
    (AddCommGrpCat.ofHom
      { toFun := fun r ↦ ⟨0, ⟨r⟩⟩
        map_zero' := rfl
        map_add' := fun _ _ ↦ IndObj.ext (add_zero 0).symm rfl })
    fun w ↦ by
      ext r
      let r₀ : R := r
      apply IndObj.ext (smul_zero (i.diagonal w))
      apply AugModR.ext
      change (w • (⟨0, ⟨r₀⟩⟩ : IndObj i (AugModR R A ε))).centre.val = w.s₀ * r₀
      simp

abbrev f₁ := overlap R A ε .first
abbrev f₂ := overlap R A ε .second

def i₁ : I₁ ⟶ Pₐ :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨x.outer, 0, x.centre⟩
      map_add' := fun _ _ ↦ ArmObj.ext rfl (add_zero 0).symm rfl
      map_smul' := fun w x ↦ by
        let x' : IndObj .first (AugModR R A ε) := x
        change (⟨(w • x').outer, 0, (w • x').centre⟩ : WedgeP R A ε) = w • ⟨x'.outer, 0, x'.centre⟩
        apply ArmObj.ext <;> apply AugModR.ext <;> simp [Outer.diagonal, Outer.entry] }

def i₂ : I₂ ⟶ Pₐ :=
  ModuleCat.ofHom
    { toFun := fun x ↦ ⟨0, x.outer, x.centre⟩
      map_add' := fun _ _ ↦ ArmObj.ext (add_zero 0).symm rfl rfl
      map_smul' := fun w x ↦ by
        let x' : IndObj .second (AugModR R A ε) := x
        change (⟨0, (w • x').outer, (w • x').centre⟩ : WedgeP R A ε) = w • ⟨0, x'.outer, x'.centre⟩
        apply ArmObj.ext <;> apply AugModR.ext <;> simp [Outer.diagonal, Outer.entry] }

theorem square : CommSq (f₁ R A ε) (f₂ R A ε) (i₁ R A ε) (i₂ R A ε) := ⟨rfl⟩

lemma shortExact : (square R A ε).shortComplex.ShortExact := by
  apply PushoutExt.shortExact
  · intro x y h
    exact congrArg (fun z : IndObj .first (AugModR R A ε) ↦ z.centre.val) h
  · intro p
    exact ⟨⟨p.x₁, p.x₀⟩, ⟨p.x₂, 0⟩, ArmObj.ext (add_zero _) (zero_add _) (add_zero _)⟩
  · intro a b h
    change (⟨a.outer + 0, 0 + b.outer, a.centre + b.centre⟩ : WedgeP R A ε) = 0 at h
    rw [add_zero, zero_add] at h
    have hx : a.centre + b.centre = 0 := congrArg ArmObj.x₀ h
    exact ⟨a.centre.val, IndObj.ext (congrArg ArmObj.x₁ h).symm rfl,
      IndObj.ext (neg_zero.trans (congrArg ArmObj.x₂ h).symm)
        (eq_neg_of_add_eq_zero_right hx).symm⟩

/-- The central copy of R generates Hom(K,P). Every morphism on it
extends along the first arm by multiplying the inclusion by a scalar. -/
lemma extend (h : K₀ ⟶ Pₐ) : ∃ a : I₁ ⟶ Pₐ, f₁ R A ε ≫ a = h := by
  let c := (h.hom (1 : R)).x₀.val
  refine ⟨c • i₁ R A ε, ?_⟩
  apply (TriAlg3.adjExtZero₀.homEquiv (ModuleCat.of R R) Pₐ).injective
  apply (cancel_mono (eval₀PIso R A ε).hom).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  change ε (algebraMap R A c) * 1 = c
  rw [AlgHom.commutes, mul_one]
  rfl

open PushoutExt

/-- The overlap is projective. Only the lifting problem in degree zero remains. -/
lemma difference_surjective {n : ℕ} (z : Ext K₀ Pₐ n) :
    ∃ (a : Ext I₁ Pₐ n) (b : Ext I₂ Pₐ n), res (f₁ R A ε) a - res (f₂ R A ε) b = z := by
  cases n with
  | zero =>
    obtain ⟨h, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
    obtain ⟨a, rfl⟩ := extend R A ε h
    exact ⟨Ext.mk₀ a, 0, by simp [res, Ext.mk₀_comp_mk₀]⟩
  | succ n =>
    have h := (TriAlg3.adjExtZero₀.extEquiv (X := ModuleCat.of R R)
      (Y := Pₐ) (n := n + 1)).subsingleton_congr.mpr (ext_succ_R_zero R _ n)
    exact ⟨0, 0, h.elim _ _⟩

end ArmSquare

/-- Degree-0 part of Lemma 5.4: `arm₁Ext 0` is bijective and `arm₂Ext 0 = arm₁Ext 0`. -/
lemma arm₁Ext_zero_bijective : Function.Bijective (arm₁Ext R A ε 0) := by
  have hinj : Function.Injective (arm₁Ext R A ε 0) :=
    Function.LeftInverse.injective (eval₁Ext_arm₁Ext R A ε 0)
  refine ⟨hinj, fun y ↦ ?_⟩
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  -- Any `W`-endomorphism of `P` is scalar multiplication by `(f.hom ⟨0, 0, ⟨1⟩⟩).x₀.val`.
  let r : R := (f.hom ⟨0, 0, ⟨1⟩⟩).x₀.val
  let fM : ModuleCat.of A (AugModR R A ε) ⟶ ModuleCat.of A (AugModR R A ε) :=
    (AugModR.endEquiv R A ε).symm r
  refine ⟨Ext.mk₀ fM, ?_⟩
  change (Ext.mk₀ fM).mapExactFunctor (armFunctor₁ R A ε) = Ext.mk₀ f
  rw [Ext.mapExactFunctor_mk₀]
  congr 1
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  -- The two arrows and the central projector read all three coordinates
  -- at vertex zero. Thus the action of f on the central line determines f.
  let z : WedgeP R A ε := ⟨0, 0, ⟨1⟩⟩
  let x' : WedgeP R A ε := x
  have coord (w : WedgeAlg R A) (t : R)
      (h : w • x' = (⟨0, 0, t, 0, 0⟩ : WedgeAlg R A) • z) :
      (w • f.hom x').x₀.val = r * t := by
    rw [← map_smul, h, map_smul]
    simp [mul_comm, r, z]
  change (⟨⟨r * x'.x₁.val⟩, ⟨r * x'.x₂.val⟩, ⟨r * x'.x₀.val⟩⟩ : WedgeP R A ε) = f.hom x'
  symm
  apply ArmObj.ext <;> apply AugModR.ext
  · simpa using coord ⟨0, 0, 0, ⟨1⟩, 0⟩ x'.x₁.val
      (by apply ArmObj.ext <;> apply AugModR.ext <;> simp [z])
  · simpa using coord ⟨0, 0, 0, 0, ⟨1⟩⟩ x'.x₂.val
      (by apply ArmObj.ext <;> apply AugModR.ext <;> simp [z])
  · simpa using coord ⟨0, 0, 1, 0, 0⟩ x'.x₀.val
      (by apply ArmObj.ext <;> apply AugModR.ext <;> simp [z])

lemma arm₂Ext_zero_eq_arm₁Ext_zero
    (x : Ext (ModuleCat.of A (AugModR R A ε)) (ModuleCat.of A (AugModR R A ε)) 0) :
    arm₂Ext R A ε 0 x = arm₁Ext R A ε 0 x := by
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  change ((Ext.mk₀ (arm2ToP R A ε).inv).comp
      ((Ext.mk₀ f).mapExactFunctor (armFunctor₂ R A ε)) (zero_add 0)).comp
        (Ext.mk₀ (arm2ToP R A ε).hom) (add_zero 0) =
      (Ext.mk₀ f).mapExactFunctor (armFunctor₁ R A ε)
  rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  congr 1

/-- Positive-degree part of Lemma 5.4: `(eval₁Ext (n+1), eval₂Ext (n+1))` is bijective. -/
theorem wedge_ext_succ_bijective (n : ℕ) :
    Function.Bijective
      (fun y : Ext (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε))
          (ModuleCat.of (WedgeAlg R A) (WedgeP R A ε)) (n + 1) ↦
        (eval₁Ext R A ε (n + 1) y, eval₂Ext R A ε (n + 1) y)) := by
  constructor
  · intro y z h
    apply sub_eq_zero.mp
    refine PushoutExt.eq_zero_of_restrictions (ArmSquare.shortExact R A ε)
      (ArmSquare.difference_surjective R A ε) (y - z) ?_ ?_
    · have h₁ : eval₁Ext R A ε (n+1) (y - z) = 0 :=
        (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Prod.fst h))
      rw [eval₁Ext, onSelfExt_eq_zero_iff] at h₁
      apply (adjInd₁ R A).extEquiv.injective
      rw [map_zero, PushoutExt.res, (adjInd₁ R A).extEquiv_naturality_right, h₁, Ext.comp_zero]
    · have h₂ : eval₂Ext R A ε (n+1) (y - z) = 0 :=
        (map_sub _ _ _).trans (sub_eq_zero.mpr (congrArg Prod.snd h))
      rw [eval₂Ext, onSelfExt_eq_zero_iff] at h₂
      apply (adjInd₂ R A).extEquiv.injective
      rw [map_zero, PushoutExt.res, (adjInd₂ R A).extEquiv_naturality_right, h₂, Ext.comp_zero]
  · rintro ⟨a, b⟩
    refine ⟨arm₁Ext R A ε (n + 1) a + arm₂Ext R A ε (n + 1) b, Prod.ext ?_ ?_⟩
    · dsimp only; rw [map_add, eval₁Ext_arm₁Ext, eval₁Ext_arm₂Ext_succ, add_zero]
    · dsimp only; rw [map_add, eval₂Ext_arm₁Ext_succ, eval₂Ext_arm₂Ext, zero_add]

end SelfExtensions

end Functors

end WedgeAlg

end IntegralARC.Endomorphism
